module

public import SpectralRegularisation.Implementation.RootBatchReconstructedProjectorMarksWork
public import SpectralRegularisation.Implementation.RootBatchGeneralGainBankWork

@[expose] public section

/-! The physically executed sign routine works on approximate reconstructed
unit directions up to independent phases. For the same actual sign words,
it produces the m/25 potential gain used by a batch update. This reuses the
physical_unit_signs execution and the original source-projector gain lemma. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace NLARootBatch.Gather
open WithLp DeterministicSpectralRegularisation NLARootGeneralCandidate NLAResolventTrueVectors
  NLAResolventVectorAccuracy NLASpectralBounds NLAPolynomialProjectorBounds NLARootLocalStagePotential NLARootBatch.Packed
open scoped Matrix.Norms.L2Operator

theorem reconstructed_sign_step {r s : ℕ} (p : Parameters) (D : SourceData p.n r s) (E : CMatrix p.n)
    (z : Fin p.n→ℂ) (pick : Selected D z) (m : ℕ) (size : m=paperM p.n p.depth)
    (ids : Fin m→Fin p.n) (inj : Function.Injective ids) (near : ∀ i,‖z i-D.μ i‖≤D.H⁻¹^(60*p.n))
    (score : Fin p.n→ℝ) (flags : ∀ j,4*M p<score (ids j)) (upper : ∀ j,score (ids j)≤4*trueRatio D (ids j))
    (fast : accelerated p) (L R base : ℕ) (a : MachineState) (pc : a.pc=0) (arena : a.indices 110900=base)
    (left right : Fin m→EuclideanSpace ℂ (Fin p.n))
    (lc : phaseAccurate left (trueRows D z pick ids)) (rc : phaseAccurate right (trueCols D z pick ids))
    (panel : ConventionalSignInputs true (fun _ : Fin m=>(1:ℝ))
      (fun i j=>star (left i j)) (fun i j=>star (right i j)) L R 0 (NLAMemoryBaseCompiler.logicalView base a)) :
    ∃ (t : ℕ) (f : MachineState),execute shiftedSignsCode t a=some f ∧ Halted shiftedSignsCode f ∧
      t≤3400*p.n*m ∧ (∀ x,x<base → f.memory x=a.memory x) ∧
      SignBank p.n f (rawBase m p.n base) (nomBase m p.n base) ∧
      let U:=storedOutputDirection p.n f.memory (base+scaledOutputBase m p.n)
      let V:=storedOutputDirection p.n f.memory (base+(scaledOutputBase m p.n+p.n))
      ‖U‖≤1/2 ∧ ‖V‖≤1/2 ∧
      ∀ (u v : EuclideanSpace ℂ (Fin p.n)),‖U-u‖≤signEps p.n p.L → ‖V-v‖≤signEps p.n p.L →
      ∀ (A : ℕ) (c τ : ℂ),PhaseChoice p ⟨D.B,E⟩ (rankDirection u v) (rankDirection U V) A c τ →
      potential p (phasePoint p ⟨D.B,E⟩ (rankDirection u v) (rankDirection U V) τ)≥
        potential p ⟨D.B,E⟩+(m:ℝ)/25 ∧
      frob (((p.radius:ℂ)*τ) • rankDirection u v-((p.radius:ℂ)*τ) • rankDirection U V)≤eta p := by
  have hn : 1≤p.n:=by have:=p.order;omega
  obtain ⟨ln,rn⟩:=true_entries_nonzero D z pick ids near
  have ep:=measured_energy hn left _ ln lc
  have eq:=measured_energy hn right _ rn rc
  obtain ⟨k,t,logic,f,ex,h,ct,rel,early,_,sig⟩:=physical_unit_signs (by rw [size];exact (paperM_bounds p).1)
    (show 1≤p.n by have:=p.order;omega) _ _ L R base a pc arena panel
    (fun i=>by simpa [signEnergy,observedSignCoefficients,List.sum_ofFn] using ep i)
    (fun i=>by simpa [signEnergy,observedSignCoefficients,List.sum_ofFn] using eq i)
  obtain ⟨S,sz,un,vn,marks⟩:=approx_projector_set p D z pick ids inj near score flags upper left right lc rc logic.memory sig
  have cr : NLAMemoryBaseCompiler.CoreRel 110900 110901 base logic f:=⟨rel.registers,rel.indices,rel.base_value,rel.memory⟩
  refine ⟨2*t,f,ex,h,by nlinarith only [ct],early,measured_bank (by have:=p.order;omega) _ _ logic f cr sig,?_⟩
  dsimp only
  rw [physical_direction cr,physical_direction cr]
  refine ⟨un,vn,?_⟩
  intro u v du dv A c τ phase
  have out:=gain_of_selected_marks p D E u v _ _ du dv fast S (by simpa only [←size] using sz) un vn marks A c τ phase
  simpa only [size] using out


theorem reconstructed_gain_bank {r s : ℕ} (p : Parameters) (D : SourceData p.n r s) (E : CMatrix p.n)
    (z : Fin p.n→ℂ) (pick : Selected D z) (m : ℕ) (size : m=paperM p.n p.depth)
    (ids : Fin m→Fin p.n) (inj : Function.Injective ids) (near : ∀ i,‖z i-D.μ i‖≤D.H⁻¹^(60*p.n))
    (score : Fin p.n→ℝ) (flags : ∀ j,4*M p<score (ids j)) (upper : ∀ j,score (ids j)≤4*trueRatio D (ids j))
    (fast : accelerated p) (L R base : ℕ) (a : MachineState) (pc : a.pc=0) (arena : a.indices 110900=base)
    (left right : Fin m→EuclideanSpace ℂ (Fin p.n))
    (lc : phaseAccurate left (trueRows D z pick ids)) (rc : phaseAccurate right (trueCols D z pick ids))
    (panel : ConventionalSignInputs true (fun _ : Fin m=>(1:ℝ))
      (fun i j=>star (left i j)) (fun i j=>star (right i j)) L R 0 (NLAMemoryBaseCompiler.logicalView base a)) :
    ∃ (t : ℕ) (f : MachineState),execute shiftedSignsCode t a=some f ∧ Halted shiftedSignsCode f ∧
      t≤3400*p.n*m ∧ (∀ x,x<base → f.memory x=a.memory x) ∧
      GainBank p D.B E m f (rawBase m p.n base) (nomBase m p.n base) := by
  obtain ⟨t,f,ex,h,ct,fr,bank,lu,rv,g⟩:=reconstructed_sign_step p D E z pick m size ids inj near score flags upper fast L R base a pc arena left right lc rc panel
  refine ⟨t,f,ex,h,ct,fr,⟨bank,lu,rv,?_⟩⟩
  intro u v du dv A c τ ph
  exact (g u v du dv A c τ ph).1

end NLARootBatch.Gather
end

