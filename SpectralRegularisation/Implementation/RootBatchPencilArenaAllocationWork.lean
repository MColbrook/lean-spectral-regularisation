module

public import SpectralRegularisation.Implementation.RootBatchPencilPackArenaWork

@[expose] public section

/-! Address arithmetic allocates all five strided packing regions from
the high end of the presently live memory and the retained entry count. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Log.Pack
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootBatch.Log

def arenaOf (N H B frontier : ℕ) (live : recordBase N B H≤frontier) : Arena :=
  let T:=frontier+(2+2*N)
  let K:=T+2*H
  let L:=K+2*H*H
  let V:=L+2*H*N
  let R:=V+2*N*(H+1)
  ⟨N,H,B,T,K,L,V,R,by
    unfold recordBase at live
    have e : H*(2*(3*N+1))=(6*N+2)*H:=by ring
    rw [e];omega,le_rfl,le_rfl,le_rfl,le_rfl⟩

def areaArgs : List Assignment := [.literal 131210 0,.literal 131211 1,.literal 131212 2,
  .add 131200 130800 131210,.add 131201 130802 131211,
  .mul 131213 131212 131200,.add 131214 131212 131213,.add 131203 31 131214,
  .mul 131215 131212 131201,.add 131204 131203 131215,
  .mul 131216 131215 131201,.add 131205 131204 131216,
  .mul 131217 131215 131200,.add 131206 131205 131217,
  .add 131218 131201 131211,.mul 131219 131213 131218,.add 131207 131206 131219,
  .add 131208 131207 131217]

theorem area_layout (s : MachineState) (pc : s.pc=0)
    (live : recordBase (s.indices 130800) (s.indices 131202) (s.indices 130802+1)≤s.indices 31) :
    let a:=arenaOf _ _ _ _ live
    let f:=run areaArgs s
    execute (program areaArgs) 18 s=some f ∧ Halted (program areaArgs) f ∧ a.Ports f ∧
      f.indices 131208=a.R+2*a.N*a.H ∧ f.memory=s.memory ∧ f.registers=s.registers ∧
      (∀ i : ℕ, (i<131200 ∨ 131219 < i) → f.indices i=s.indices i) := by
  intro a f
  have ex:=program_correct areaArgs s pc
  refine ⟨ex.1,ex.2.1,?_,?_,run_memory _ _,run_reals _ _,?_⟩
  · simp [f,a,Arena.Ports,n,h,base,areaArgs,arenaOf,run,applyAssignment,destination,value,Function.update]
  · simp [f,a,areaArgs,arenaOf,run,applyAssignment,destination,value,Function.update,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
  · intro i hi;apply run_index_outside;intro w hw
    have ne : i∉areaArgs.map destination:=by simp [areaArgs,destination];omega
    exact fun eq=>ne (List.mem_map.mpr ⟨w,hw,eq.symm⟩)

end NLARootBatch.Log.Pack
end
