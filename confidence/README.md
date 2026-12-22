# A fixed experiment for binary edit distance

Theorem 8 in the [companion note](../note/criteria.pdf) concerns a **sampling procedure**. This directory documents one local evaluation. The archive contains independent draws only in the sense of the intended mathematical model. No claim of provable physical randomness, external preregistration, independent replication or a certified implementation is made.

- [plan.json](plan.json) records the fixed design and the rule for all eight pairs. [sample-lock.json](sample-lock.json) binds it to the raw file [sample.bin](sample.bin). The local timestamps have no external attestation. The binary file holds eight pairs of words, in order. Within a pair, each word occupies 524,288 bytes, least significant bit first in each byte. The inputs came from a single call to Python's `secrets.token_bytes`. [draw.py](draw.py) is provided for provenance. It refuses to overwrite this draw.
- [measurements.json](measurements.json) gives individual costs and the two orientations. The two implementations use the bit-vector approach of [Myers (1999)](https://doi.org/10.1145/316542.316550). One passes strip-boundary increments in a skewed vector schedule. The other treats the entire pattern as a long integer and propagates carries, interchanging the two strings. They share an algorithmic idea, source file and compiler.
- [controls.json](controls.json) reports runtime checks, comparisons to ordinary dynamic programming, all ordered pairs of 8-bit words padded by a common zero suffix and 48 sample windows. The short unpadded comparison uses the fact that appending a common suffix preserves Levenshtein distance. One inequality follows by appending matches. For the converse, inspect the final operation and use the one-letter Lipschitz property to see that a terminal gap cannot improve on matching equal last letters. Repeat.
- The uniform product law is a modelling assumption for interpreting these outputs. For $k=2^{22}$, $r=8$, $u=24576$, $s=370$ and total cost $Y$, the interval is $[(Y-u)/(kr)-1/s,(Y+u)/(kr)]$. The Lean theorem bounds the probability over fresh independent uniform inputs that this interval misses the limit by less than $1/30000000$. It does not make either endpoint a deterministic bound.

## Reproduction

Use a little-endian Linux x86-64 system with Python 3.11 or later and a C++20-capable GCC. All commands below run locally. Run the following quick checks in this directory.

```sh
python3 -B verify.py
python3 -IB design.py
```

They check the recorded results, preset constants and hashes. To recompute every distance, make a fresh copy containing only the following inputs and source files. The commands keep the original results intact. Set `TMPDIR` to an executable filesystem if required. Set the worker count between 1 and 16 according to the available CPU. Systems without AVX-512 use the slower scalar strip implementation.

```sh
work=$(mktemp -d)
cp sample.bin plan.json sample-lock.json design.py draw.py distance.cpp \
   evaluate.py controls.py control.cpp verify.py "$work/"
cd "$work"
python3 -IB controls.py
python3 -B evaluate.py 4
python3 -B verify.py
```

The evaluation saves a completed task before recording the next. Reuse the same work directory and compiler to resume. Compare distances and the rational endpoints. Elapsed times and timestamps vary. There is no reason to rerun the draw for reproduction. The controls use GCC's address and undefined-behaviour sanitizers.

Under Jiarui Xu's direction, OpenAI Codex prepared the sampling design, proof, code and report and ran the checks. See the [project disclosure](../formalization.yaml) for the scope of review.
