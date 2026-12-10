module

public import SpectralRegularisation.Implementation.RootAssemblyMixedReferencePriceWork
public import SpectralRegularisation.Implementation.RootLocalStagePotentialLogBudgetWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MixedReference
open DeterministicSpectralRegularisation NLARootLocalStagePotential
open scoped Matrix.Norms.L2Operator

/-- Use the seed discriminant and the actual norm-controlled reference
to supply the finite fuel and absolute potential budget for the controller. -/
theorem spectral_priced_outer (p : Parameters) (seed : CMatrix p.n) (body : Program) (I Out : MachineState → Prop)
    (point : MachineState → Point p.n) (rate bill : ℝ) (hr : 0≤rate) (hb : 0≤bill)
    (seedGap : (p.delta/(8*(p.n:ℝ)))^(d p)≤‖seed.charpoly.discr‖)
    (feasible : ∀ a, I a → (point a).B.charpoly.discr≠0 ∧ ‖(point a).B‖≤2)
    (exit : ∀ a, I a → (a.indices 114016=0 ∨ 3≤a.indices 114016) → Out (frame a (finish body)))
    (advance : ∀ a, I a → (a.indices 114016=1 ∨ a.indices 114016=2) →
      ∃ t f, execute body t (frame a 0)=some f ∧ Halted body f ∧
        ((I f ∧ potential p (point a)+1≤potential p (point f) ∧ (t:ℝ)+5≤rate*(potential p (point f)-potential p (point a))) ∨
        ((f.indices 114016=0 ∨ 3≤f.indices 114016) ∧ Out (frame f (finish body)) ∧
          (point f).B.charpoly.discr≠0 ∧ ‖(point f).B‖≤2 ∧
          (t:ℝ)+5≤bill+rate*(potential p (point f)-potential p (point a)+2))))
    (s : MachineState) (start : I s) (floor : Real.log ‖seed.charpoly.discr‖-2≤potential p (point s)) :
    ∃ t f, execute (code body) t {s with pc:=0}=some f ∧ Halted (code body) f ∧ Out f ∧
      (t:ℝ)≤rate*(2*(p.n:ℝ)^2*(p.L:ℝ)+4)+bill+4 := by
  let baseline := Real.log ‖seed.charpoly.discr‖
  let top := baseline+2*(p.n:ℝ)^2*(p.L:ℝ)
  let phi := fun a => potential p (point a)
  have ceiling (a : MachineState) (simple : (point a).B.charpoly.discr≠0) (norm : ‖(point a).B‖≤2) : phi a<top := by
    have cap := potential_upper p seed (point a) seedGap simple norm
    dsimp [phi,top,baseline]
    linarith only [cap]
  let fuel := 2*p.n^2*p.L+2
  have room : top≤phi s+(fuel:ℝ) := by dsimp [top,baseline,phi,fuel];push_cast;linarith only [floor]
  obtain ⟨t,f,ex,h,result,cost⟩ := priced_outer_execution body I Out phi top rate bill hr hb
    (fun a ia => ceiling a (feasible a ia).1 (feasible a ia).2) exit (fun a ia go => by
      obtain ⟨t,f,ex,h,step⟩ := advance a ia go
      refine ⟨t,f,ex,h,?_⟩
      rcases step with yes|⟨flag,done,simple,norm,price⟩
      · exact Or.inl yes
      · exact Or.inr ⟨flag,done,ceiling f simple norm,price⟩) fuel s room start
  refine ⟨t,f,ex,h,result,?_⟩
  have limit : top-phi s+2≤2*(p.n:ℝ)^2*(p.L:ℝ)+4 := by dsimp [top,baseline,phi];linarith only [floor]
  linarith only [cost,mul_le_mul_of_nonneg_left limit hr]
end NLARootBatch.MixedReference
end
