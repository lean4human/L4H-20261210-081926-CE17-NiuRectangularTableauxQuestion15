import Mathlib

open Filter
open scoped BigOperators Topology

/-- Cells of a rectangle with k + 2 rows and width n, in coordinate order. -/
def NiuQ15Target.Cell (k n : ℕ) :=
  {p : Fin (k + 2) × ℕ // p.2 < n}

instance (k n : ℕ) : PartialOrder (NiuQ15Target.Cell k n) :=
  inferInstanceAs (PartialOrder {p : Fin (k + 2) × ℕ // p.2 < n})

/-- A standard tableau is a strictly increasing bijective zero-based labeling. -/
def NiuQ15Target.Tableau (k n : ℕ) :=
  {e : NiuQ15Target.Cell k n ≃ Fin (∑ _row : Fin (k + 2), n) // StrictMono e}

/-- The zero-based label in row two, column one, extended by zero at width zero. -/
def NiuQ15Target.descent (k n : ℕ) (t : NiuQ15Target.Tableau k n) : ℕ :=
  if hn : 0 < n then (t.1 ⟨(1, 0), hn⟩).val else 0

noncomputable def NiuQ15Target.eventProbability {α : Type*} (event : α → Prop) : ℝ :=
  (Nat.card {t : α // event t} : ℝ) / (Nat.card α : ℝ)

noncomputable def NiuQ15Target.tailProbability (k n r : ℕ) : ℝ :=
  NiuQ15Target.eventProbability fun t : NiuQ15Target.Tableau k n =>
    r ≤ NiuQ15Target.descent k n t

noncomputable def NiuQ15Target.pointProbability (k n r : ℕ) : ℝ :=
  NiuQ15Target.eventProbability fun t : NiuQ15Target.Tableau k n =>
    NiuQ15Target.descent k n t = r

noncomputable def NiuQ15Target.oddEntryProbability (k n : ℕ) : ℝ :=
  NiuQ15Target.eventProbability fun t : NiuQ15Target.Tableau k n =>
    Odd (NiuQ15Target.descent k n t + 1)

noncomputable def NiuQ15Target.limitTail (K r : ℕ) : ℝ :=
  ((r + (K - 1)).choose (K - 1) : ℝ) * ((K : ℝ)⁻¹) ^ r

noncomputable def NiuQ15Target.limitMass (K r : ℕ) : ℝ :=
  (r : ℝ) * ((r + (K - 1)).choose (K - 2) : ℝ) / (K : ℝ) ^ (r + 1)

/-- Niu's Question 15 for every fixed row count k + 2. -/
def wishpool_target_prop : Prop :=
  ∀ k : ℕ,
    (∀ r, Tendsto (fun n => NiuQ15Target.tailProbability k n r) atTop
      (𝓝 (NiuQ15Target.limitTail (k + 2) r))) ∧
    (∀ r, Tendsto (fun n => NiuQ15Target.pointProbability k n r) atTop
      (𝓝 (NiuQ15Target.limitMass (k + 2) r))) ∧
    HasSum (NiuQ15Target.limitMass (k + 2)) 1 ∧
    Tendsto (NiuQ15Target.oddEntryProbability k) atTop
      (𝓝 ((((k : ℝ) + 2) / ((k : ℝ) + 3)) ^ (k + 2)))
