module

public import SpectralRegularisation.Implementation.RootBatchRawCofactorScaleWork
public import SpectralRegularisation.Implementation.RootBatchBinaryScaleOutputWork
public import SpectralRegularisation.Implementation.LocalIterationMixedMomentGeometryWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 100000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

def scaleAndDivide (left : Bool) := sequenceProgram selectedScaleCode (compactScaleProgram left)

theorem scale_keeps_panel_inputs {a f : MachineState} {t : ℕ} (run : execute selectedScaleCode t a=some f) (left : Bool) :
    f.indices (selectedPanel left)=a.indices (selectedPanel left) ∧ f.indices 143000=a.indices 143000 ∧ f.indices 143010=a.indices 143010 := by
  constructor
  · cases left <;> exact execute_keeps_index _ _ _ _ _ (by unfold programKeepsIndex;decide +kernel) run
  · constructor <;> exact execute_keeps_index _ _ _ _ _ (by unfold programKeepsIndex;decide +kernel) run

theorem divide_by_selected_norm (left : Bool) (a : MachineState) (pc : a.pc=0) (B : ℕ) (exp : a.indices 140=B)
    (N V : ℝ) (np : 0<N) (vp : 0≤V) (near : 399*N/400≤V ∧ V≤401*N/400)
    (bounds : 19*V^2/20≤a.memory (a.indices 132699) ∧ a.memory (a.indices 132699)≤21*V^2/20)
    (span : (1/2:ℝ)^B<lowerLength (Real.sqrt (a.memory (a.indices 132699))))
    (arena : compactRowBase a left+2*a.indices 143000≤a.indices 125) :
    ∃ t f P,execute (scaleAndDivide left) t a=some f ∧ Halted (scaleAndDivide left) f ∧
      t≤56*(Nat.clog 2 (B+6)+1)+18*a.indices 143000+56 ∧
      f.registers 132605=P ∧ isBinaryScale P ∧ N/2≤P ∧ P≤2*N ∧
      (∀ j<a.indices 143000,NLAPolynomialDegree.readComplex f.memory (compactRowBase a left) j=
        NLAPolynomialDegree.readComplex a.memory (compactRowBase a left) j/(P:ℂ)) ∧
      (∀ x,x<a.indices 125 → (x<compactRowBase a left ∨ compactRowBase a left+2*a.indices 143000≤x) → f.memory x=a.memory x) := by
  obtain ⟨t,b,ex,h,clk,dy,lo,hi,old⟩:=physical_candidate_dyadic a pc B exp N V np vp near bounds span
  let c:={b with pc:=0}
  have cp : 0<c.registers 132605:=(by positivity : 0<N/2).trans_le lo
  obtain ⟨col,width,idx⟩:=scale_keeps_panel_inputs ex left
  have cw : c.indices 143000=a.indices 143000:=width
  have base : compactRowBase c left=compactRowBase a left:=by
    change b.indices (selectedPanel left)+2*(b.indices 143010*b.indices 143000)=_
    rw [col,idx,width];rfl
  obtain ⟨g,run,done,words,keep,_,scale⟩:=scale_compact_row left c rfl cp
  refine ⟨_,_,c.registers 132605,execute_sequence _ _ _ _ _ _ _ ex h run,halted_sequence _ _ _ done,?_,scale,dy,lo,hi,?_,?_⟩
  · rw [cw];omega
  · intro j hj
    have v:=words j (cw.symm ▸ hj)
    rw [base] at v
    have pre:=NLALocalIterationMixedMomentGeometry.complex_prefix a.memory c.memory (a.indices 125) (compactRowBase a left) j old (by omega)
    change NLAPolynomialDegree.readComplex g.memory _ j=_
    rw [v,pre]
  · intro x hx outside
    have bound : x<compactRowBase c left ∨ compactRowBase c left+2*c.indices 143000≤x:=by rwa [base,cw]
    exact (keep x bound).trans (old x hx)
end NLARootBatch.Packed
end
