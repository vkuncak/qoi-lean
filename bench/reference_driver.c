#define _POSIX_C_SOURCE 200809L
#define QOI_NO_STDIO
#define QOI_IMPLEMENTATION
#include "reference/qoi.h"

#include <inttypes.h>
#include <stdio.h>
#include <time.h>

static void fail(const char *message) {
    fprintf(stderr, "%s\n", message);
    exit(EXIT_FAILURE);
}

static uint64_t nanos(void) {
    struct timespec now;
    if (clock_gettime(CLOCK_MONOTONIC, &now) != 0) {
        fail("clock_gettime failed");
    }
    return (uint64_t)now.tv_sec * 1000000000 + (uint64_t)now.tv_nsec;
}

static void write_file(const char *path, const void *data, size_t size) {
    FILE *file = fopen(path, "wb");
    if (!file || fwrite(data, 1, size, file) != size || fclose(file) != 0) {
        fail("could not write benchmark output");
    }
}

int main(int argc, char **argv) {
    if (argc != 8) {
        fail("Usage: qoi-bench-c raw width height channels iterations encoded decoded");
    }
    qoi_desc input = {
        .width = (unsigned int)strtoul(argv[2], NULL, 10),
        .height = (unsigned int)strtoul(argv[3], NULL, 10),
        .channels = (unsigned char)strtoul(argv[4], NULL, 10),
        .colorspace = QOI_SRGB,
    };
    const unsigned long iterations = strtoul(argv[5], NULL, 10);
    if (input.width == 0 || input.width > 8192 ||
        input.height == 0 || input.height > 8192 ||
        (input.channels != 3 && input.channels != 4) || iterations == 0) {
        fail("invalid benchmark dimensions, channels, or iteration count");
    }
    const size_t raw_size = (size_t)input.width * input.height * input.channels;
    void *raw = malloc(raw_size);
    FILE *file = fopen(argv[1], "rb");
    if (!raw || !file || fread(raw, 1, raw_size, file) != raw_size ||
        fgetc(file) != EOF || fclose(file) != 0) {
        fail("could not read the raw fixture");
    }

    uint64_t encode_nanos = 0;
    uint64_t decode_nanos = 0;
    for (unsigned long i = 0; i <= iterations; ++i) {
        qoi_desc output;
        int encoded_size;
        const uint64_t start = nanos();
        void *encoded = qoi_encode(raw, &input, &encoded_size);
        const uint64_t middle = nanos();
        if (!encoded) fail("C encode failed");
        void *decoded = qoi_decode(encoded, encoded_size, &output, 0);
        const uint64_t stop = nanos();
        if (!decoded || input.width != output.width || input.height != output.height ||
            input.channels != output.channels) {
            fail("C decode failed or returned different metadata");
        }
        if (i == 0) {
            write_file(argv[6], encoded, (size_t)encoded_size);
            write_file(argv[7], decoded, raw_size);
        } else {
            encode_nanos += middle - start;
            decode_nanos += stop - middle;
        }
        free(decoded);
        free(encoded);
    }
    free(raw);
    printf("%" PRIu64 " %" PRIu64 "\n", encode_nanos, decode_nanos);
    return EXIT_SUCCESS;
}
