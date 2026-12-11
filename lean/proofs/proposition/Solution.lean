-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Combinatorics.Partitions.NiuQ15

private theorem niuQ15_eventProbability_eq {α : Type*} [Fintype α] (event : α → Prop) :
    NiuQ15Target.eventProbability event = NiuQ15.eventProbability event := by
  have card_eq : Nat.card α = Fintype.card α := by
    simp only [Nat.card_eq_fintype_card]
  unfold NiuQ15Target.eventProbability NiuQ15.eventProbability
  rw [card_eq]

private theorem niuQ15_tailProbability_eq (k n r : ℕ) :
    NiuQ15Target.tailProbability k n r = NiuQ15.rectangleTailProbability k n r := by
  unfold NiuQ15Target.tailProbability NiuQ15.rectangleTailProbability
  exact niuQ15_eventProbability_eq (fun t : NiuQ15.StandardTableau (NiuQ15.rectangle (k + 1) n) =>
    r ≤ NiuQ15.rectangleDescent k n t)

private theorem niuQ15_pointProbability_eq (k n r : ℕ) :
    NiuQ15Target.pointProbability k n r = NiuQ15.rectanglePointProbability k n r := by
  unfold NiuQ15Target.pointProbability NiuQ15.rectanglePointProbability
  exact niuQ15_eventProbability_eq (fun t : NiuQ15.StandardTableau (NiuQ15.rectangle (k + 1) n) =>
    NiuQ15.rectangleDescent k n t = r)

private theorem niuQ15_oddEntryProbability_eq (k : ℕ) :
    NiuQ15Target.oddEntryProbability k = NiuQ15.rectangleOddEntryProbability k := by
  funext n
  unfold NiuQ15Target.oddEntryProbability NiuQ15.rectangleOddEntryProbability
  exact niuQ15_eventProbability_eq (fun t : NiuQ15.StandardTableau (NiuQ15.rectangle (k + 1) n) =>
    Odd (NiuQ15.rectangleDescent k n t + 1))

theorem wishpool_solution : wishpool_target_prop := by
  intro k
  obtain ⟨tail, point, mass, oddEntry⟩ := NiuQ15.rectangleQuestion15 k
  refine ⟨?_, ?_, mass, ?_⟩
  · intro r
    simpa only [niuQ15_tailProbability_eq] using tail r
  · intro r
    simpa only [niuQ15_pointProbability_eq] using point r
  · simpa only [niuQ15_oddEntryProbability_eq] using oddEntry
