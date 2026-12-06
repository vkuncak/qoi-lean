import Bench.Driver

def main : List String → IO Unit :=
  QOIBenchmark.run "qoi-bench" QOI.encode QOI.decode
