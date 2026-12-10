module

public import SpectralRegularisation.Implementation.RootSeedConjugationSetupWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedConjugationMachine
open DeterministicSpectralRegularisation
open NLARootSeedKrylovMachine

theorem Layout.source_end {s : MachineState} (h : Layout s) :
    ∀base ∈ [s.indices 15,s.indices 16,s.indices 17,s.indices 18],
      base+2*(s.indices 0*s.indices 0) ≤ s.indices 19 :=by
  have hh:=h.hu
  have hu:=h.uv
  have hv:=h.vk
  have hk:=h.kw
  intro base hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl <;> omega

theorem source_matrix_two (n W B source : ℕ) (s x y : MachineState)
    (hs : source+2*(n*n) ≤ W) (hWB : W+2*(n*n) ≤ B)
    (hX : SpanFrame s x W (n*n)) (hY : SpanFrame x y B (n*n)) :
    NLARootSeedKrylovWordBridge.matrixWords n source y.memory=
      NLARootSeedKrylovWordBridge.matrixWords n source s.memory :=by
  exact (NLARootSeedInitializedMachine.span_matrix n B (n*n) source x y hY
      (Or.inl (by omega))).trans
    (NLARootSeedInitializedMachine.span_matrix n W (n*n) source s x hX (Or.inl hs))

theorem source_matrix_three (n W B source : ℕ) (s x y z : MachineState)
    (hs : source+2*(n*n) ≤ W) (hWB : W+2*(n*n) ≤ B)
    (hX : SpanFrame s x W (n*n)) (hY : SpanFrame x y B (n*n))
    (hZ : SpanFrame y z W (n*n)) :
    NLARootSeedKrylovWordBridge.matrixWords n source z.memory=
      NLARootSeedKrylovWordBridge.matrixWords n source s.memory :=by
  exact (NLARootSeedInitializedMachine.span_matrix n W (n*n) source y z hZ (Or.inl hs)).trans
    (source_matrix_two n W B source s x y hs hWB hX hY)

theorem triple_values {s x y z : MachineState} (hL : Layout s)
    (hX : SpanFrame s x (s.indices 19) (s.indices 0*s.indices 0))
    (hY : SpanFrame x y (s.indices 20) (s.indices 0*s.indices 0))
    (hZ : SpanFrame y z (s.indices 19) (s.indices 0*s.indices 0))
    (hvH : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 19) x.memory=
      NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 17) s.memory*
        NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 15) s.memory)
    (hWU : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 20) y.memory=
      NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 19) x.memory*
        NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 16) x.memory)
    (hvK : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 19) z.memory=
      NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 17) y.memory*
        NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 18) y.memory) :
    NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 20) z.memory=
        NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 17) s.memory*
          NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 15) s.memory*
          NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 16) s.memory ∧
    NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 19) z.memory=
        NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 17) s.memory*
          NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 18) s.memory :=by
  have hU : NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 16) x.memory=
      NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 16) s.memory :=
    NLARootSeedInitializedMachine.span_matrix _ _ _ _ s x hX
      (Or.inl (hL.source_end _ (by simp)))
  have hV:=source_matrix_two _ _ _ _ s x y (hL.source_end (s.indices 17) (by simp)) hL.wb hX hY
  have hK:=source_matrix_two _ _ _ _ s x y (hL.source_end (s.indices 18) (by simp)) hL.wb hX hY
  constructor
  · exact (NLARootSeedInitializedMachine.span_matrix _ _ _ _ y z hZ (Or.inr hL.wb)).trans
      (by simpa only [hvH,hU] using hWU)
  · simpa only [hV,hK] using hvK

theorem triple_outside {s x y z : MachineState}
    (hX : SpanFrame s x (s.indices 19) (s.indices 0*s.indices 0))
    (hY : SpanFrame x y (s.indices 20) (s.indices 0*s.indices 0))
    (hZ : SpanFrame y z (s.indices 19) (s.indices 0*s.indices 0)) :
    ∀addr,
      (addr < s.indices 19 ∨ s.indices 19+2*(s.indices 0*s.indices 0) ≤ addr) →
      (addr < s.indices 20 ∨ s.indices 20+2*(s.indices 0*s.indices 0) ≤ addr) →
      z.memory addr=s.memory addr :=by
  intro addr hW hB
  exact (hZ addr hW).trans ((hY addr hB).trans (hX addr hW))

theorem conjugation_clock_bound (n : ℕ) :
    8+1+5+1+NLAOrdinaryRectangularProductProgram.clock n n+1+
      5+1+NLAOrdinaryRectangularProductProgram.clock n n+1+
      5+1+NLAOrdinaryRectangularProductProgram.clock n n+1+7+1 ≤ 100*(n+1)^3 :=by
  unfold NLAOrdinaryRectangularProductProgram.clock
  ring_nf
  omega

end NLARootSeedConjugationMachine
end
