-- trureturing-ref: 1c5fcd13fc7d041dd64ee6ff2bb9a69d4f4085b6
import Target
import D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaCliqueDegree

open D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaCliqueDegree (result)

theorem wishpool_solution : wishpool_target_prop := by
  intro d hd
  let : NeZero d := ⟨by omega⟩
  refine ⟨d, SimpleGraph.completeGraph (Fin d), inferInstance, ?_, 2 * d + 1, ?_⟩
  · rw [(result.{0, 0} d hd).1]
    omega
  · intro V _ G connected _ large contains host
    obtain ⟨clique⟩ := contains
    obtain ⟨A, groupA, _, S, zeroFree, symmetric, degree, ⟨embedding⟩⟩ := host
    let : AddCommGroup A := groupA
    have upper := (result d hd).2.1 S zeroFree symmetric degree connected embedding clique
    omega
