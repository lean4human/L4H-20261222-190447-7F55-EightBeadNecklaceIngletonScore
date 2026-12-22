import Target

namespace NecklaceWitness

abbrev Coordinate := Fin 4
abbrev Atom := Coordinate × Coordinate × Coordinate × Coordinate

/-- The integer numerator of the mass on the scale of fortieths. -/
def weight : Atom → ℕ
  | (a, b, c, d) =>
    if b = a then
      if c = a ∧ d = b then 4
      else if c = a - 1 ∧ d = b + 1 then 1 else 0
    else if b = a + 1 then
      if c = a ∧ d = b then 4
      else if c = a + 1 ∧ d = b - 1 then 1 else 0
    else 0

noncomputable def law (x : Atom) : ℝ := (weight x : ℝ) / 40

def fiberWeight {β : Type} [Fintype β] [DecidableEq β] (f : Atom → β) (v : β) : ℕ :=
  ∑ x ∈ Finset.univ.filter (fun x => f x = v), weight x

def histogram {β : Type} [Fintype β] [DecidableEq β] (f : Atom → β) : Multiset ℕ :=
  (Finset.univ : Finset β).val.map (fiberWeight f)

noncomputable def histogramEntropy (counts : Multiset ℕ) : ℝ :=
  (counts.map (fun w : ℕ => Real.negMulLog ((w : ℝ) / 40))).sum

theorem entropy_histogram {β : Type} [Fintype β] [DecidableEq β] (f : Atom → β) :
    entropyOfMap law f = histogramEntropy (histogram f) := by
  calc
    _ = ∑ y : β, Real.negMulLog ((fiberWeight f y : ℝ) / 40) := by
      unfold entropyOfMap
      apply Finset.sum_congr rfl
      intro y _
      simp only [law, fiberWeight, Nat.cast_sum, Finset.sum_div]
    _ = _ := by
      simp only [histogramEntropy, histogram, Finset.sum_eq_multiset_sum,
        Multiset.map_map, Function.comp_apply]

def aOf (x : Atom) : Coordinate := x.1
def bOf (x : Atom) : Coordinate := x.2.1
def cOf (x : Atom) : Coordinate := x.2.2.1
def dOf (x : Atom) : Coordinate := x.2.2.2

theorem numerator_marginal :
    ∀ a b : Coordinate, (∑ c : Coordinate, ∑ d : Coordinate, weight (a, b, c, d)) =
        if b.val = a.val ∨ b.val = (a.val + 1) % 4 then 5 else 0 := by
  decide +kernel

theorem extends_necklace : IsExtensionOf (necklaceLaw 4) law := by
  refine ⟨fun x => by unfold law; positivity, ?_⟩
  intro a b
  simp only [law, ← Finset.sum_div, ← Nat.cast_sum, numerator_marginal, necklaceLaw]
  split <;> norm_num

theorem histogram_a : histogram aOf = ([10, 10, 10, 10] : Multiset ℕ) := by
  decide +kernel

theorem histogram_b : histogram bOf = ([10, 10, 10, 10] : Multiset ℕ) := by
  decide +kernel

theorem histogram_ab :
    histogram (fun x => (aOf x, bOf x)) =
      ↑(List.replicate 8 0 ++ List.replicate 8 5 : List ℕ) := by
  decide +kernel

theorem histogram_ac :
    histogram (fun x => (aOf x, cOf x)) =
      ↑(List.replicate 4 0 ++ List.replicate 8 1 ++ List.replicate 4 8 : List ℕ) := by
  decide +kernel

theorem histogram_bd :
    histogram (fun x => (bOf x, dOf x)) =
      ↑(List.replicate 4 0 ++ List.replicate 8 1 ++ List.replicate 4 8 : List ℕ) := by
  decide +kernel

theorem histogram_ad :
    histogram (fun x => (aOf x, dOf x)) =
      ↑(List.replicate 8 0 ++ List.replicate 8 5 : List ℕ) := by
  decide +kernel

theorem histogram_bc :
    histogram (fun x => (bOf x, cOf x)) =
      ↑(List.replicate 8 0 ++ List.replicate 8 5 : List ℕ) := by
  decide +kernel

theorem histogram_cd :
    histogram (fun x => (cOf x, dOf x)) =
      ↑(List.replicate 8 1 ++ List.replicate 8 4 : List ℕ) := by
  decide +kernel

theorem histogram_abc :
    histogram (fun x => (aOf x, bOf x, cOf x)) =
      ↑(List.replicate 48 0 ++ List.replicate 8 1 ++ List.replicate 8 4 : List ℕ) := by
  decide +kernel

theorem histogram_abd :
    histogram (fun x => (aOf x, bOf x, dOf x)) =
      ↑(List.replicate 48 0 ++ List.replicate 8 1 ++ List.replicate 8 4 : List ℕ) := by
  decide +kernel

theorem score_terms :
    ingletonValue law =
      -(entropyOfMap law aOf + entropyOfMap law bOf) +
      entropyOfMap law (fun x => (aOf x, bOf x)) +
      entropyOfMap law (fun x => (aOf x, cOf x)) +
      entropyOfMap law (fun x => (bOf x, cOf x)) +
      entropyOfMap law (fun x => (aOf x, dOf x)) +
      entropyOfMap law (fun x => (bOf x, dOf x)) -
      entropyOfMap law (fun x => (aOf x, bOf x, cOf x)) -
      entropyOfMap law (fun x => (aOf x, bOf x, dOf x)) -
      entropyOfMap law (fun x => (cOf x, dOf x)) := by
  unfold ingletonValue mutualInfoOf condMutualInfoOf aOf bOf cOf dOf
  ring

theorem score : ingletonValue law = Real.log (4 / 5) := by
  rw [score_terms]
  simp only [entropy_histogram, histogram_a, histogram_b, histogram_ab, histogram_ac,
    histogram_ad, histogram_bc, histogram_bd, histogram_abc, histogram_abd, histogram_cd]
  simp only [histogramEntropy, Multiset.map_coe, Multiset.sum_coe, List.map_append,
    List.map_replicate, List.sum_append, List.sum_replicate, nsmul_eq_mul]
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have h8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have h10 : Real.log (10 : ℝ) = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  have h40 : Real.log (40 : ℝ) = 3 * Real.log 2 + Real.log 5 := by
    rw [show (40 : ℝ) = 8 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num), h8]
  norm_num [Real.negMulLog_def, Real.log_div, h4, h8, h10, h40]
  ring

theorem witness_attains :
    ∃ p : Atom → ℝ, IsExtensionOf (necklaceLaw 4) p ∧ ingletonValue p = Real.log (4 / 5) :=
  ⟨law, extends_necklace, score⟩

end NecklaceWitness
