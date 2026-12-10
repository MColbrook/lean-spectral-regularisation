module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetTaylorAxisWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetListedNearWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARootBatch.MomentGeometry
def singletonAxisArgs (side column:Bool):List Assignment:=[
  .literal 193178 1,.literal 193179 0,.mul (axisBase column 193142) 193225 193175,
  .literal (axisBase column 193144) 1,.add (axisBase column 193146) 190565 193179,
  .add (axisBase column 193148) (if side then 192135 else 192132) 190566,
  .add (axisBase column 193150) 190302 193178]
def singletonAxis (G cap bit W label T:ℕ):Axis:=⟨G*cap,1,bit,W+label,T+1⟩
theorem singleton_axis (side column:Bool)(a:MachineState)(pc:a.pc=0):
    ∃ f,execute (program (singletonAxisArgs side column)) 7 a=some f ∧ Halted (program (singletonAxisArgs side column)) f ∧
      axisAt column f=singletonAxis (a.indices 193225) (a.indices 193175) (a.indices 190565)
        (a.indices (if side then 192135 else 192132)) (a.indices 190566) (a.indices 190302) ∧
      f.memory=a.memory ∧ f.registers=a.registers ∧
      ∀ k,k∉(singletonAxisArgs side column).map destination → f.indices k=a.indices k:=by
  have op:=program_correct (singletonAxisArgs side column) a pc
  refine ⟨_,op.1,op.2.1,?_,run_memory _ _,run_reals _ _,?_⟩
  · cases column <;>cases side <;>simp [axisAt,axisBase,singletonAxis,singletonAxisArgs,run,applyAssignment,destination,value]
  · intro k ok;apply run_index_outside;intro op hit eq;exact ok (List.mem_map.mpr ⟨op,hit,eq.symm⟩)
theorem taylor_axis_within (h T k q pos cap first bit:ℕ)(level:h≤T)(flag:bit=0 ∨ bit=1)(active:bit=1 → first<k):
    (taylorAxis h k q cap pos first bit).active=0 ∨
      (taylorAxis h k q cap pos first bit).first+(taylorAxis h k q cap pos first bit).active ≤(T+1)*k*q:=by
  rcases flag with rfl|rfl
  · left;simp [taylorAxis]
  · right;have h1:=Nat.mul_le_mul_right k (Nat.succ_le_succ level)
    rw [Nat.succ_mul] at h1
    have leMul:=Nat.mul_le_mul_right k level
    have lo:=active rfl
    have upto:h*k+first+1≤(T+1)*k:=by rw [Nat.add_mul,Nat.one_mul];omega
    have bound:=Nat.mul_le_mul_right q upto
    simpa [taylorAxis,Nat.add_mul] using bound
theorem singleton_axis_within {k T G cap W:ℕ}{x:Fin k→ℂ}{z:ℂ}{a:MachineState}
    (choice:NearChoice x z T a):
    (singletonAxis G cap (a.indices 190565) W (a.indices 190566) T).active=0 ∨
      (singletonAxis G cap (a.indices 190565) W (a.indices 190566) T).first+
        (singletonAxis G cap (a.indices 190565) W (a.indices 190566) T).active≤W+k+1:=by
  rcases choice.1 with none|one
  · left;exact none
  · right;obtain ⟨i,eq⟩:=choice.2.2 one;dsimp [singletonAxis];have:=i.isLt;omega
end NLARootBatch.LocalTarget
end
