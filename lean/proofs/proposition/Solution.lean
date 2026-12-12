-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Combinatorics.Partitions.NiuQ15

private theorem niuQ15_eventProbability_eq {α : Type*} [Fintype α] (event : α → Prop) :
    NiuQ15Target.eventProbability event = NiuQ15.eventProbability event := by
  have card_eq : Nat.card α = Fintype.card α := by
    simp only [Nat.card_eq_fintype_card]
  unfold NiuQ15Target.eventProbability NiuQ15.eventProbability
  rw [card_eq]

private theorem niuQ15_tailProbability_eq (k r : ℕ) :
    (fun n => NiuQ15Target.tailProbability k n r) =
      (fun n => NiuQ15.rectangleTailProbability k n r) := by
  funext n
  unfold NiuQ15Target.tailProbability NiuQ15.rectangleTailProbability
  exact niuQ15_eventProbability_eq (fun t : NiuQ15.StandardTableau (NiuQ15.rectangle (k + 1) n) =>
    r ≤ NiuQ15.rectangleDescent k n t)

private theorem niuQ15_pointProbability_eq (k r : ℕ) :
    (fun n => NiuQ15Target.pointProbability k n r) =
      (fun n => NiuQ15.rectanglePointProbability k n r) := by
  funext n
  unfold NiuQ15Target.pointProbability NiuQ15.rectanglePointProbability
  exact niuQ15_eventProbability_eq (fun t : NiuQ15.StandardTableau (NiuQ15.rectangle (k + 1) n) =>
    NiuQ15.rectangleDescent k n t = r)

private theorem niuQ15_oddEntryProbability_eq (k : ℕ) :
    NiuQ15Target.oddEntryProbability k = NiuQ15.rectangleOddEntryProbability k := by
  funext n
  unfold NiuQ15Target.oddEntryProbability NiuQ15.rectangleOddEntryProbability
  exact niuQ15_eventProbability_eq (fun t : NiuQ15.StandardTableau (NiuQ15.rectangle (k + 1) n) =>
    Odd (NiuQ15.rectangleDescent k n t + 1))

namespace NiuQ15

open Analytic

private theorem targetLimitTail_eq (k r : ℕ) :
    NiuQ15Target.limitTail (k + 2) r = limitTail (k + 2) r := by
  first
  | rfl
  | simp only [NiuQ15Target.limitTail, limitTail, tailCoefficient, div_eq_mul_inv, inv_pow]

private theorem targetLimitMass_eq (k : ℕ) :
    NiuQ15Target.limitMass (k + 2) = limitMass (k + 2) := by
  funext r
  rfl

end NiuQ15

theorem wishpool_solution : wishpool_target_prop := by
  intro k
  obtain ⟨tail, point, mass, oddEntry⟩ := NiuQ15.rectangleQuestion15 k
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r
    rw [niuQ15_tailProbability_eq k r, NiuQ15.targetLimitTail_eq k r]
    exact tail r
  · intro r
    rw [niuQ15_pointProbability_eq k r, NiuQ15.targetLimitMass_eq k]
    exact point r
  · rw [NiuQ15.targetLimitMass_eq k]
    exact mass
  · rw [niuQ15_oddEntryProbability_eq k]
    exact oddEntry
