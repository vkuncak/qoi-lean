import Bench.Driver
import QOI.Fast
import QOI.Experiments

def main (args : List String) : IO Unit :=
  QOIBenchmark.run "qoi-bench-staged" QOI.Experiments.encodeStaged QOI.Fast.decode args
