# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact computation for floor continued fractions over imaginary quadratic orders. | Sections 6, 9 | 1 s |
| `paper/figures/descent_architecture.py` | Generate Figure 1: proof architecture and Delta = -7 affine branch map (300 DPI). | not named in the text | 2 s |
| `paper/figures/hero_floor_cf.py` | Generate wide hero graphical abstract (aspect ~3.6:1, 300 DPI) for floor-cf. | not named in the text | 1 s |
| `paper/ouropen_emit.py` | Record computed values for the paper. | not named in the text | used by `compute.py` |

## How to run

Start Python programs with `python3` from the directory containing the program.
The timed programs ran in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
The timed runs used Python 3.11.2.
The Python import scan found matplotlib.

These files belong to the edition 2026-12-30-v7 of the paper.

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `efe49ab18526e639cb5d4216d9928dd1cf527f7bee224bbe5728ebf603a6ff1c`; of this copy: `bb101e0b4cdac11f3bf5b64f1d859bc5dce301e21e2b51c0d37cc3573bd0340f`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. Also, the description explains local file access. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `e46084afd6a7709245362cf87a8d4a1d521dc233348d2c63a7a5fe151cdf1d5c`.
