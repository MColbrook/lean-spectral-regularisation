module

/- Reachable-state representation for the concrete read-only annulus scan.
   These predicates are proved from raw words by setup and actual transitions. -/
public import SpectralRegularisation.Implementation.AnnulusScanMachineWork
public import SpectralRegularisation.Implementation.AnnulusScanLogicWork

@[expose] public section

noncomputable section
namespace NLAAnnulusScanRepresentation
open DeterministicSpectralRegularisation NLAAnnulusScanMachine NLAAnnulusScanLogic
  NLAAnnulusInterval NLAAnnulusNumerics

structure LoopRep (m left right i j : ℕ) (eta : ℝ) (s : MachineState) : Prop where
  pc : s.pc=9
  count : s.indices 0=m
  leftBase : s.indices 15=left
  rightBase : s.indices 16=right
  one : s.indices 3=1
  cursor : s.indices 1=i
  annulus : s.indices 4=j
  innerRadius : s.registers 0=inner m j eta
  outerRadius : s.registers 1=outer m j eta
  scale : s.registers 2=psi m^3

theorem setup_rep (m left right : ℕ) (eta : ℝ) (s : MachineState)
    (hCount : s.indices 0=m) (hLeft : s.indices 15=left) (hRight : s.indices 16=right)
    (hEta : s.registers 0=eta) (hPsi : s.registers 5=psi m) :
    LoopRep m left right 0 0 eta (setupState s) := by
  constructor <;> simp [setupState,hCount,hLeft,hRight,hEta,hPsi,NLAAnnulusInterval.inner,outer,pow_succ,mul_comm]

theorem skip_rep (m left right i j : ℕ) (eta : ℝ) (s : MachineState)
    (h : LoopRep m left right i j eta s) : LoopRep m left right (i+1) j eta (skipState s) := by
  rcases h with ⟨hp,hc,hl,hr,ho,hi,hj,ha,hb,hs⟩
  constructor <;> simp_all [skipState,loadedUpper]

theorem hit_rep (m left right i j : ℕ) (eta : ℝ) (s : MachineState)
    (h : LoopRep m left right i j eta s) : LoopRep m left right (i+1) (j+1) eta (hitState s) := by
  rcases h with ⟨hp,hc,hl,hr,ho,hi,hj,ha,hb,hs⟩
  constructor <;> simp_all [hitState,loadedPair,loadedUpper,inner_step,outer_step]

theorem setup_frames (s : MachineState) :
    (setupState s).memory=s.memory ∧
    (∀ r, 19 ≤ r → (setupState s).indices r=s.indices r) ∧
    (∀ r, 7 ≤ r → (setupState s).registers r=s.registers r) := by
  exact ⟨(state_memory s).1,fun r hr => ((state_frames s).1 r hr).1,
    fun r hr => ((state_frames s).2 r hr).1⟩

theorem skip_frames (s : MachineState) :
    (skipState s).memory=s.memory ∧
    (∀ r, 19 ≤ r → (skipState s).indices r=s.indices r) ∧
    (∀ r, 7 ≤ r → (skipState s).registers r=s.registers r) := by
  exact ⟨(state_memory s).2.1,fun r hr => ((state_frames s).1 r hr).2.1,
    fun r hr => ((state_frames s).2 r hr).2.1⟩

theorem hit_frames (s : MachineState) :
    (hitState s).memory=s.memory ∧
    (∀ r, 19 ≤ r → (hitState s).indices r=s.indices r) ∧
    (∀ r, 7 ≤ r → (hitState s).registers r=s.registers r) := by
  exact ⟨(state_memory s).2.2.1,fun r hr => ((state_frames s).1 r hr).2.2.1,
    fun r hr => ((state_frames s).2 r hr).2.2.1⟩

end NLAAnnulusScanRepresentation
end
