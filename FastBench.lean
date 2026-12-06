import Bench.Driver
import QOI.Fast

def main : List String → IO Unit :=
  QOIBenchmark.run "qoi-bench-fast" QOI.Fast.encode QOI.Fast.decode
