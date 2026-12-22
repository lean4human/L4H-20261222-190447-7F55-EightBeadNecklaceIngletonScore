import Mathlib

/-- Shannon entropy in nats of the image of a finite mass function `p` on `Ω` under a map `f`:
the sum over the values `y` of `negMulLog` of the total mass of the fibre of `y`, so that
`negMulLog 0 = 0` as in the convention of Section 2 of the edition. -/
noncomputable def entropyOfMap {Ω β : Type} [Fintype Ω] [Fintype β] [DecidableEq β]
    (p : Ω → ℝ) (f : Ω → β) : ℝ :=
  ∑ y : β, Real.negMulLog (∑ ω ∈ Finset.univ.filter (fun ω => f ω = y), p ω)

/-- The `n`-necklace law of Section 3 and Section 8 of the edition: the pair `(a, b)` takes values
in `Fin n`, with mass `1 / (2 n)` when `b = a` or `b = a + 1` modulo `n`, and mass zero otherwise. -/
noncomputable def necklaceLaw (n : ℕ) (x : Fin n × Fin n) : ℝ :=
  if x.2.val = x.1.val ∨ x.2.val = (x.1.val + 1) % n then 1 / (2 * (n : ℝ)) else 0

/-- Mutual information `I(f, g) = H(f) + H(g) - H(f g)` in nats under the mass function `p`. -/
noncomputable def mutualInfoOf {Ω β γ : Type} [Fintype Ω] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] (p : Ω → ℝ) (f : Ω → β) (g : Ω → γ) : ℝ :=
  entropyOfMap p f + entropyOfMap p g - entropyOfMap p (fun ω => (f ω, g ω))

/-- Conditional mutual information `I(f, g | h) = H(f h) + H(g h) - H(f g h) - H(h)` in nats. -/
noncomputable def condMutualInfoOf {Ω β γ δ : Type} [Fintype Ω] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    (p : Ω → ℝ) (f : Ω → β) (g : Ω → γ) (h : Ω → δ) : ℝ :=
  entropyOfMap p (fun ω => (f ω, h ω)) + entropyOfMap p (fun ω => (g ω, h ω))
    - entropyOfMap p (fun ω => (f ω, g ω, h ω)) - entropyOfMap p h

/-- The Ingleton expression (2) of the edition for a joint mass function of `(a, b, c, d)`:
`- I(a, b) + I(a, b | c) + I(a, b | d) + I(c, d)`, in nats. -/
noncomputable def ingletonValue {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    (p : A × B × C × D → ℝ) : ℝ :=
  - mutualInfoOf p (fun ω => ω.1) (fun ω => ω.2.1)
    + condMutualInfoOf p (fun ω => ω.1) (fun ω => ω.2.1) (fun ω => ω.2.2.1)
    + condMutualInfoOf p (fun ω => ω.1) (fun ω => ω.2.1) (fun ω => ω.2.2.2)
    + mutualInfoOf p (fun ω => ω.2.2.1) (fun ω => ω.2.2.2)

/-- `p` is a joint mass function of `(a, b, c, d)` on finite alphabets whose marginal law of
`(a, b)` is `q`: all masses are nonnegative and summing over `c` and `d` gives `q`. -/
def IsExtensionOf {A B C D : Type} [Fintype C] [Fintype D]
    (q : A × B → ℝ) (p : A × B × C × D → ℝ) : Prop :=
  (∀ ω, 0 ≤ p ω) ∧ ∀ a b, ∑ c : C, ∑ d : D, p (a, b, c, d) = q (a, b)

/-- Conjecture 4 of the edition: the Ingleton score of the `4`-necklace distribution, that is the
infimum of the Ingleton values over all pairs of auxiliary variables `c` and `d` on finite
alphabets jointly distributed with `(a, b)`, equals `log (4 / 5)` in nats. Finite alphabets are
represented by `Fin m` and `Fin m'`. -/
def wishpool_target_prop : Prop :=
  IsGLB {v : ℝ | ∃ (m m' : ℕ) (p : Fin 4 × Fin 4 × Fin m × Fin m' → ℝ),
      IsExtensionOf (necklaceLaw 4) p ∧ v = ingletonValue p} (Real.log (4 / 5))
