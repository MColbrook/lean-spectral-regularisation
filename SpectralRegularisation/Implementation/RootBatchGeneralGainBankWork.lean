module

public import SpectralRegularisation.Implementation.RootBatchGeneralSignEmissionWork

@[expose] public section

/-! Supply the observed raw and normalized sign bank together with the
arbitrary-rank gain for the same execution of the compact-panel code. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace NLARootBatch.Gather
open WithLp DeterministicSpectralRegularisation NLARootGeneralCandidate NLAResolventTrueVectors
  NLAResolventVectorAccuracy NLASpectralBounds NLAPolynomialProjectorBounds NLARootLocalStagePotential NLARootBatch.Packed
open scoped Matrix.Norms.L2Operator

structure GainBank (p : Parameters) (D E : CMatrix p.n) (m : ℕ) (f : MachineState) (raw nom : Bool→ℕ) : Prop where
  signs : SignBank p.n f raw nom
  left : ‖storedOutputDirection p.n f.memory (nom false)‖≤1/2
  right : ‖storedOutputDirection p.n f.memory (nom true)‖≤1/2
  gain : ∀ (u v : EuclideanSpace ℂ (Fin p.n)),
    ‖storedOutputDirection p.n f.memory (nom false)-u‖≤signEps p.n p.L →
    ‖storedOutputDirection p.n f.memory (nom true)-v‖≤signEps p.n p.L →
    ∀ (A : ℕ) (c τ : ℂ),PhaseChoice p ⟨D,E⟩ (rankDirection u v)
      (rankDirection (storedOutputDirection p.n f.memory (nom false)) (storedOutputDirection p.n f.memory (nom true))) A c τ →
      potential p (phasePoint p ⟨D,E⟩ (rankDirection u v)
        (rankDirection (storedOutputDirection p.n f.memory (nom false)) (storedOutputDirection p.n f.memory (nom true))) τ)≥
        potential p ⟨D,E⟩+(m:ℝ)/25

theorem choose_gain_bank {r s : ℕ} (p : Parameters) (D : SourceData p.n r s) (E : CMatrix p.n)
    (z : Fin p.n→ℂ) (pick : Selected D z) (m : ℕ) (size : m=paperM p.n p.depth)
    (ids : Fin m→Fin p.n) (inj : Function.Injective ids) (near : ∀ i,‖z i-D.μ i‖≤D.H⁻¹^(60*p.n))
    (score : Fin p.n→ℝ) (flags : ∀ j,4*M p<score (ids j)) (upper : ∀ j,score (ids j)≤4*trueRatio D (ids j))
    (fast : accelerated p) (L R base : ℕ) (a : MachineState) (pc : a.pc=0) (arena : a.indices 110900=base)
    (panel : ConventionalSignInputs true (fun _ : Fin m=>(1:ℝ))
      (fun i j=>sourceLeft D (z (ids i)) (pick.lr (ids i)) 0 j)
      (fun i j=>sourceRight D (z (ids i)) (pick.rc (ids i)) j 0) L R 0 (NLAMemoryBaseCompiler.logicalView base a)) :
    ∃ (t : ℕ) (f : MachineState),execute shiftedSignsCode t a=some f ∧ Halted shiftedSignsCode f ∧
      t≤3400*p.n*m ∧ (∀ x,x<base → f.memory x=a.memory x) ∧
      GainBank p D.B E m f (rawBase m p.n base) (nomBase m p.n base) := by
  obtain ⟨t,f,ex,h,ct,fr,bank,lu,rv,g⟩:=emitted_sign_step p D E z pick m size ids inj near score flags upper fast L R base a pc arena panel
  refine ⟨t,f,ex,h,ct,fr,⟨bank,lu,rv,?_⟩⟩
  intro u v l r A c τ ph
  exact (g u v l r A c τ ph).1

end NLARootBatch.Gather
end
