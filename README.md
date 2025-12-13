Lean IMP
========

## Build instructions

The project depends on the Lean `smt` package, which bundles a static `cvc5`
distribution compiled against libc++. When using the upstream LLVM/Clang tools
packaged under `/usr/local/bin`, the libc++ headers are not discovered
automatically. Install the libc++ development packages and point Clang to the
headers before running `lake build`:

```bash
sudo apt-get install -y libc++-14-dev libc++abi-14-dev
export CPLUS_INCLUDE_PATH=/usr/lib/llvm-14/include/c++/v1
cd lean-imp
lake build
```

If you want the environment variable to be always available, add the `export`
line to your shell startup file (e.g. `~/.bashrc`).