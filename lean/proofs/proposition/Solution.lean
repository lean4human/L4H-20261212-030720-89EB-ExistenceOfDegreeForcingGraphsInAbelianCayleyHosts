-- trureturing-ref: a227424c6c10539c2a6825b32f70aba37ff6f2c2
import Mathlib
import D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaCliqueDegree

open D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaCliqueDegree (result)

universe u v

theorem wishpool_solution :
  ∀ d : ℕ, 3 ≤ d →
    ∃ (m : ℕ) (F : SimpleGraph (Fin m)) (decAdj : DecidableRel F.Adj),
      letI := decAdj
      F.maxDegree ≤ d ∧
      ∃ N : ℕ, ∀ (V : Type v) [Fintype V] (G : SimpleGraph V),
        G.Connected → 2 ≤ Fintype.card V → N ≤ Fintype.card V →
        Nonempty (F ↪g G) →
        ¬ (∃ (A : Type u) (groupA : AddCommGroup A),
          letI := groupA
          Finite A ∧
          ∃ S : Finset A, 0 ∉ S ∧ (∀ s ∈ S, -s ∈ S) ∧ S.card = d ∧
            Nonempty (G ↪g SimpleGraph.addCayley (S : Set A))) := by
  intro d hd
  letI : NeZero d := ⟨by omega⟩
  refine ⟨d, SimpleGraph.completeGraph (Fin d), inferInstance, ?_, 2 * d + 1, ?_⟩
  · rw [(result.{0, 0} d hd).1]
    omega
  · intro V _ G connected _ large contains host
    obtain ⟨clique⟩ := contains
    obtain ⟨A, groupA, _, S, zeroFree, symmetric, degree, ⟨embedding⟩⟩ := host
    letI : AddCommGroup A := groupA
    have upper := (result d hd).2.1 S zeroFree symmetric degree connected embedding clique
    omega
