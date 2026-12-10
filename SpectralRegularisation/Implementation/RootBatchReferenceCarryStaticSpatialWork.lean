module

public import SpectralRegularisation.Implementation.RootBatchPaidRegisterListWork
public import SpectralRegularisation.Implementation.RootBatchReferenceStaticSourceWindowsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceCurrentQueryGeometryWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 30000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.LaneGuard NLARootBatch.MomentConstruction NLARootBatch.ReferenceTransport
  NLAResolventTrueVectors NLARootBatch.PrecisionGroups NLARootBatch.Packed NLARootBatch.LocalTarget NLABalancedRecoveryStageSequence
/-- Source and integer-bank fields that a once-per-reference workspace must return to the caller. -/
def staticCarry:List ℕ:=[114003,114352,120002,120003,120004,180000,180012,180013,181210,181211,181212,181213,
  185150,185151,186203,187460,187461,187462,187463,187464,187465,187466,190302,190379,190520,190522,190523,106180,
  194000,194001,194002,194003,194004,194005,194006,194007,194010,194011,194012,194013,194014,194015,194016,194017]
theorem carry_small (i:ℕ)(h:i∈staticCarry):i<220000:=by
  simp only [staticCarry,List.mem_cons,List.not_mem_nil,or_false] at h;omega
def carryStatic (body:Program):=protect body staticCarry
theorem carry_static {body:Program}{a g:MachineState}{t:ℕ}(pc:a.pc=0)(ex:execute body t a=some g)(hg:Halted body g):
    ∃f,execute (carryStatic body) (t+7*staticCarry.length) a=some f ∧ Halted (carryStatic body) f ∧ f.memory=g.memory ∧
    (∀i,i∈staticCarry → f.indices i=a.indices i ∧ f.registers i=a.registers i) ∧
    (∀i,i<220000 → i∉staticCarry → f.indices i=g.indices i) ∧ f.indices 31=g.indices 31:=by
  have reset:({a with pc:=0}:MachineState)=a:=by cases a;simpa using pc.symm
  obtain ⟨f,go,h,mem,ix,re⟩:=protect_many (s:=a) (by rwa [reset]) hg staticCarry carry_small
  rw [reset] at go
  refine ⟨f,go,h,mem,?_,?_,?_⟩
  · intro i hi;exact ⟨by simpa [hi] using ix i (carry_small i hi),by simpa [hi] using re i (carry_small i hi)⟩
  · intro i lo no;simpa [no] using ix i lo
  · simpa [show 31∉staticCarry by decide] using ix 31 (by decide)
end NLARootBatch.MomentGeometry
end
