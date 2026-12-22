# An attaining extension for the eight-bead necklace

The Lean theorem `NecklaceWitness.witness_attains` exhibits two four-valued auxiliary variables extending the four-necklace law. Its Ingleton expression is exactly $\log(4/5)$ in nats. This establishes the upper bound for the infimum. The lower bound over arbitrary finite auxiliary alphabets remains open.

The distribution is due to Laszlo Csirmaz and Elod P. Csirmaz. There are eight atoms of mass $1/10$ and eight of mass $1/40$. Lean verifies the marginal and computes the entropies by enumerating the integer masses of the projected fibers. [Source, Sections 8.1–8.3 and Conjecture 4](https://arxiv.org/pdf/2612.04559v2)

## Reproduce the Lean check

From the repository root, use the Lean toolchain and Mathlib revision already pinned in `lean/environment`. The commands use a temporary directory for the generated Lean artifacts.

```sh
set -eu
repo=$(pwd -P)
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
git show 1f9322f82e20a689348d724d63416f24f55d289b:lean/targets/proposition/Target.lean > "$scratch/Target.lean"
printf '%s  %s\n' d944f13881d7d991fe348d1c8f676b886e0bb79371094042a24ad8a558144dce "$scratch/Target.lean" | shasum -a 256 -c
cp "$repo/research/eight-bead-necklace-witness/NecklaceWitness.lean" "$scratch/"
printf '%s\n' 'import NecklaceWitness' '#print axioms NecklaceWitness.witness_attains' > "$scratch/Check.lean"
cd "$repo/lean/environment"
lake exe cache get
lake env sh -eu -c '
  cd "$1"
  export LEAN_PATH="$1${LEAN_PATH:+:$LEAN_PATH}"
  lean -t0 -DwarningAsError=true -o Target.olean Target.lean
  lean -t0 -DwarningAsError=true -o NecklaceWitness.olean NecklaceWitness.lean
  lean -t0 -DwarningAsError=true Check.lean
' sh "$scratch"
```

The axiom report lists `propext`, `Classical.choice` and `Quot.sound`.
