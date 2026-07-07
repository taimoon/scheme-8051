#!/bin/bash
set -xe
export PATH=$(realpath ./sdcc-4.6.0/bin):$PATH
rm -rf build
mkdir -p build
cp scheme.c build/
cp util.c build/
cp uart.c build/
cp *.scm build/
pushd build
sdcc --std=c23 \
    --fomit-frame-pointer \
    --model-large -mmcs51 \
    scheme.c -o scheme.ihx \
    --code-loc  0x0000 \
    --code-size 0x8000 \
    --xram-loc  0x8000 \
    --xram-size 0x4000 \
    --out-fmt-ihx
cat scheme.mem
cat test.scm interp.scm kernel.scm > inp.scm
cat inp.scm | (s51 -t 51 -U 0 -G scheme.ihx)
s51 -t 51 -U 0 -G scheme.ihx
popd