import Bench.Driver
import QOI.Fast
import QOI.Experiments

def main (args : List String) : IO Unit :=
  QOIBenchmark.run "qoi-bench-indexed" QOI.Experiments.encodeIndexed QOI.Fast.decode args
