module

public import SpectralRegularisation.Implementation.RootBatchPaidRegisterGuardWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.LaneGuard
open DeterministicSpectralRegularisation
def protect (body:Program) : List ℕ → Program
  | [] => body
  | i::rest => protectedOne (protect body rest) i
theorem protect_many {body:Program}{s b:MachineState}{t:ℕ}
    (ex:execute body t {s with pc:=0}=some b)(hb:Halted body b)
    (keys:List ℕ)(small:∀ i∈keys, i<220000):
    ∃ f,execute (protect body keys) (t+7*keys.length) {s with pc:=0}=some f ∧
      Halted (protect body keys) f ∧ f.memory=b.memory ∧
      (∀ j,j<220000 → f.indices j=if j∈keys then s.indices j else b.indices j) ∧
      (∀ j,j<220000 → f.registers j=if j∈keys then s.registers j else b.registers j):=by
  induction keys with
  | nil => exact ⟨b,by simpa [protect] using ex,hb,rfl,by simp,by simp⟩
  | cons i rest ih =>
    obtain ⟨g,eg,hg,mg,ig,rg⟩:=ih (fun j hj=>small j (by simp [hj]))
    obtain ⟨f,ef,hf,mf,ifr,rfr⟩:=protect_one eg hg i (small i (by simp))
    refine ⟨f,by simpa [protect,Nat.mul_add,Nat.add_assoc] using ef,hf,mf.trans mg,?_,?_⟩
    · intro j h
      rw [ifr j h,ig j h]
      by_cases e:j=i <;> simp [e,List.mem_cons]
    · intro j h
      rw [rfr j h,rg j h]
      by_cases e:j=i <;> simp [e,List.mem_cons]
end NLARootBatch.LaneGuard
end
