-- trureturing-ref: 535a61d9363636db5c5fc9d172ae6101e76f057a
import Target
import D5.S3.Quantum.Semigroups.InteractionPictureAsymptotics

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply D5.S3.Quantum.Semigroups.InteractionPictureAsymptotics.result
  intro P D L hHyp
  rcases hHyp with ⟨hP, hD, hL, hFirst, hSecond⟩
  obtain ⟨m, R, G, _, hEstimate⟩ := h P D L
    ⟨hP, hD, hL, fun t _ => hFirst t, (hSecond 0).1, fun t _ => (hSecond t).2⟩
  refine ⟨m, R, G, ?_⟩
  intro t ht
  obtain ⟨C, δ, _, hδ, hBound⟩ := hEstimate t ht
  exact ⟨C, δ, hδ, hBound⟩
