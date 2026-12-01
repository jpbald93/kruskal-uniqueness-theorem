# PIN — formalisation of Kruskal's uniqueness theorem for three-way tensors

| item | value |
|---|---|
| commit (full) | `006b81562de4d2dd1a19c0243070385f25dc402f` (identifier in the development tree the verification ran on; this repository is that tree published without its history) |
| commit (short) | `006b815` |
| commit subject | `Stage Z: tamper control line accepts the gate declaration count (12 at this pin)` |
| commit date | 2026-12-01T13:25:19Z |
| note | this pin supersedes the earlier development commit `c5fca6a`, from which it differs only in `tests/tamper.sh` (its control line now accepts the gate's declaration count) |
| branch at pin | `master` (= `HEAD` of the development tree) |
| `lean-toolchain` | `leanprover/lean4:v4.33.1` |
| Lean | `Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)` |
| Mathlib revision | `0df444a360eaa60ab8c11dca51a86af692955474` (tag `v4.33.1`, "chore: bump toolchain to v4.33.1", 2026-08-21) — see note below |
| build command | `lake build` (default target `Kruskal`) |
| build job count | 1771 |
| build last line | `Build completed successfully (1771 jobs).` |
| gate line | `PASS (12 declarations, standard axioms only)` |
| modules | `ls Kruskal/*.lean \| wc -l` = 57 |
| lines | `cat Kruskal/*.lean \| wc -l` = 8705 |

## Root axiom lines (from `bash gate.sh`)

```
'Kruskal.corollary2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Kruskal.kruskal_identifiability' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Mathlib revision — note

`lake-manifest.json` does **not** record a Mathlib revision: Mathlib is a `path` dependency
(`lakefile.toml`: `path = "/home/jackagent/paperN/.lake/packages/mathlib"`), so its manifest entry
has `"type": "path"` and no `rev`. The revision above was read from that checkout
(`git -C /home/jackagent/paperN/.lake/packages/mathlib rev-parse HEAD`, clean worktree, remote
`https://github.com/leanprover-community/mathlib4`). The transitive dependencies are pinned in
`lake-manifest.json`:

| package | rev |
|---|---|
| plausible | `b7eb3304aeae834b12dda98993a37f6a41f6f0bb` |
| LeanSearchClient | `5f4d51b81cbd3f6b32b156bfad9056621a040404` |
| importGraph | `16f02aa7642864af59f1ff0e384a015994db9118` |
| proofwidgets | `4be2e3d5087eeb272cf5a8853b8f9dd025ef5957` |
| aesop | `3448c0bcc5ce01b2d1546e483ec3620e32df3d0e` |
| Qq | `92c15be17b7caf78c2ad767ec40f89052d908d81` |
| batteries | `4488d40d070b9700d4d5a6aa342f0d40c31b2a2d` |
| Cli | `6130a47896ce867c6a4a55373441e59e565bad0f` |

On a machine without `/home/jackagent/paperN`, replace the `[[require]]` block in `lakefile.toml` by
`git = "https://github.com/leanprover-community/mathlib4"`, `rev = "0df444a360eaa60ab8c11dca51a86af692955474"`,
then `lake update mathlib && lake exe cache get && lake build` (this edit is not part of the pinned tree
and has not been tested in this stage).
