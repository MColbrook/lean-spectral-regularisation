module

public import SpectralRegularisation.Implementation.RootBatchGeneralSelectedGainWork
public import SpectralRegularisation.Implementation.RootBatchGatherSourceSignsWork

@[expose] public section

/-! The translated sign code runs directly on the m selected cofactor
rows and columns at arbitrary rank. Its two physical output vectors
admit the paper's potential gain for their reconstructed references. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace NLARootBatch.Gather
open WithLp DeterministicSpectralRegularisation NLARootGeneralCandidate NLAResolventTrueVectors
  NLAResolventVectorAccuracy NLASpectralBounds NLAPolynomialProjectorBounds NLARootLocalStagePotential
open scoped Matrix.Norms.L2Operator

theorem chosen_pair_ne {n r s : ℕ} (D : SourceData n r s) (z : Fin n→ℂ) (pick : Selected D z)
    (i : Fin n) (near : ‖z i-D.μ i‖≤D.H⁻¹^(60*n)) :
    sourcePairing D (z i) (pick.rc i) (pick.lr i)≠0 := by
  obtain ⟨_,_,_,_,_,err⟩:=source_resolvent_vector_accuracy D i (z i) near (pick.rr i) (pick.rc i)
    (pick.lr i) (pick.lc i) (pick.rightMax i) (pick.leftMax i)
  have lower:=selected_true_pairing_lower D i (z i) near (pick.rr i) (pick.rc i) (pick.lr i) (pick.lc i)
    (pick.rightMax i) (pick.leftMax i)
  have truePos : 0<‖sourcePairing D (D.μ i) (pick.rc i) (pick.lr i)‖:=
    (pow_pos (inv_pos.mpr (by linarith [D.H_large] : 0<D.H)) (18*n)).trans_le lower
  have cmp:=(small_error_quarter D.dimension (norm_nonneg _) err).1
  apply norm_pos_iff.mp
  linarith

theorem compact_sign_step {r s : ℕ} (p : Parameters) (D : SourceData p.n r s) (E : CMatrix p.n)
    (z : Fin p.n→ℂ) (pick : Selected D z) (m : ℕ) (size : m=paperM p.n p.depth)
    (ids : Fin m→Fin p.n) (inj : Function.Injective ids) (near : ∀ i,‖z i-D.μ i‖≤D.H⁻¹^(60*p.n))
    (score : Fin p.n→ℝ) (flags : ∀ j,4*M p<score (ids j)) (upper : ∀ j,score (ids j)≤4*trueRatio D (ids j))
    (fast : accelerated p) (L R base : ℕ) (a : MachineState) (pc : a.pc=0) (arena : a.indices 110900=base)
    (panel : ConventionalSignInputs true (fun _ : Fin m=>(1:ℝ))
      (fun i j=>sourceLeft D (z (ids i)) (pick.lr (ids i)) 0 j)
      (fun i j=>sourceRight D (z (ids i)) (pick.rc (ids i)) j 0) L R 0 (NLAMemoryBaseCompiler.logicalView base a)) :
    ∃ (t : ℕ) (f : MachineState),execute shiftedSignsCode t a=some f ∧ Halted shiftedSignsCode f ∧
      t≤3400*p.n*m ∧ (∀ x,x<base → f.memory x=a.memory x) ∧
      let U:=storedOutputDirection p.n f.memory (base+scaledOutputBase m p.n)
      let V:=storedOutputDirection p.n f.memory (base+(scaledOutputBase m p.n+p.n))
      ‖U‖≤1/2 ∧ ‖V‖≤1/2 ∧
      ∀ (u v : EuclideanSpace ℂ (Fin p.n)),‖U-u‖≤signEps p.n p.L → ‖V-v‖≤signEps p.n p.L →
      ∀ (A : ℕ) (c τ : ℂ),PhaseChoice p ⟨D.B,E⟩ (rankDirection u v) (rankDirection U V) A c τ →
      potential p (phasePoint p ⟨D.B,E⟩ (rankDirection u v) (rankDirection U V) τ)≥
        potential p ⟨D.B,E⟩+(m:ℝ)/25 ∧
      frob (((p.radius:ℂ)*τ) • rankDirection u v-((p.radius:ℂ)*τ) • rankDirection U V)≤eta p := by
  have energy (i : Fin m):=positive_energies D (z (ids i)) (pick.rc (ids i)) (pick.lr (ids i))
    (chosen_pair_ne D z pick (ids i) (near _))
  obtain ⟨k,t,logic,f,ex,h,ct,rel,early,_,sig⟩:=physical_unit_signs (by rw [size];exact (paperM_bounds p).1)
    (show 1≤p.n by have:=p.order;omega) _ _ L R base a pc arena panel (fun i=>(energy i).1) (fun i=>(energy i).2)
  obtain ⟨S,sz,un,vn,marks⟩:=general_projector_set p D z pick ids inj near score flags upper logic.memory sig
  refine ⟨2*t,f,ex,h,by nlinarith only [ct],early,?_⟩
  dsimp only
  have cr : NLAMemoryBaseCompiler.CoreRel 110900 110901 base logic f:=⟨rel.registers,rel.indices,rel.base_value,rel.memory⟩
  rw [physical_direction cr,physical_direction cr]
  refine ⟨un,vn,?_⟩
  intro u v left right A c τ phase
  have out:=gain_of_selected_marks p D E u v _ _ left right fast S (by simpa only [←size] using sz) un vn marks A c τ phase
  simpa only [size] using out

end NLARootBatch.Gather
end
