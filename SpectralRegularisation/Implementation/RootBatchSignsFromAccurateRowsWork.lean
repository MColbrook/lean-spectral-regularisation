module

public import SpectralRegularisation.Implementation.RootBatchDirectPanelSignsWork
public import SpectralRegularisation.Implementation.RootBatchConjugateSignWitnessWork
public import SpectralRegularisation.Implementation.RootBatchOriginalQRPanelWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLANodewiseQuotient NLARootBatch.Gather
def panelVector {m : ℕ} (n : ℕ) (a : MachineState) (left : Bool) (i : Fin m) : EuclideanSpace ℂ (Fin n):=
  WithLp.toLp 2 (panelRow a left i)

theorem panel_vector_slot {m : ℕ} (n : ℕ) (a : MachineState) (left : Bool) (i : Fin m) :
    panelVector n a left i=storedSelectedRow a (a.indices (directionPanel left)+2*(i.val*n)) n:=by
  ext j
  change NLAPolynomialDegree.readComplex a.memory (a.indices (directionPanel left)) (n*i.val+j.val)=
    complexWord a.memory (a.indices (directionPanel left)+2*(i.val*n)+2*j.val)
  have eq : a.indices (directionPanel left)+2*(n*i.val+j.val)=a.indices (directionPanel left)+2*(i.val*n)+2*j.val:=by ring
  apply Complex.ext <;> simp [NLAPolynomialDegree.readComplex,complexWord,eq]

/-- The sign witnesses are computed from the reconstructed physical rows.
Their goodness inequality continues to hold after conjugation, since
every sign is real, and after positive independent target rescaling. -/
theorem signs_from_accurate_rows (a : MachineState) (pc : a.pc=0) (m n : ℕ) (hm : 1≤m) (hn : 1≤n)
    (dim : a.indices 177003=n) (cnt : a.indices 177004=m)
    (l : a.indices 177005=leftBase n m) (r : a.indices 177006=rightBase n m)
    (lp : a.indices 177001=a.indices 177002+leftBase n m) (rp : a.indices 177000=a.indices 177002+rightBase n m)
    (ideal : Bool→Fin m→EuclideanSpace ℂ (Fin n)) (P : Bool→Fin m→ℝ)
    (scale : ∀ s i,(1/2:ℝ)≤‖ideal s i‖)
    (errors : ∀ s i,‖panelVector n a s i-ideal s i‖≤1/(10000*(n:ℝ)^4)) :
    ∃ k t logic f,execute selectedPanelSigns t a=some f ∧ Halted selectedPanelSigns f ∧ t≤3400*n*m+8 ∧
      NLAMemoryBaseCompiler.CoreRel 110900 110901 (a.indices 177002) logic f ∧
      (∀ x,x<a.indices 177002 → f.memory x=a.memory x) ∧
      (∀ x,scaledOutputBase m n+2*n≤x → f.memory (a.indices 177002+x)=a.memory (a.indices 177002+x)) ∧
      ComputedSignDirections (n:=n) true (fun _ : Fin m=>(1:ℝ))
        (fun j i=>star (rescaledRead (panelVector n a true) (P true) i j))
        (fun j i=>star (rescaledRead (panelVector n a false) (P false) i j)) logic.memory k :=by
  have pos (s : Bool) (i : Fin m) : 0<∑ j : Fin n,Complex.normSq (panelRow a s i j):=
    normalized_row_positive hn (panelVector n a s i) (ideal s i) (scale s i) (errors s i)
  obtain ⟨k,t,logic,f,go,hh,clock,rel,early,late,signs⟩:=signs_from_selected_panels a pc m n hm hn dim cnt l r lp rp (pos true) (pos false)
  have conjugated:=conjugated_direction_signs (fun j i=>panelRow a true i j) (fun j i=>panelRow a false i j) _ signs
  exact ⟨k,t,logic,f,go,hh,clock,rel,early,late,rescaled_computed (panelVector n a true) (panelVector n a false) (P true) (P false) _ conjugated⟩
end NLARootBatch.Packed
end
