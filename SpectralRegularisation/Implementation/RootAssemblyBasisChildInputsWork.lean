module


public import SpectralRegularisation.Implementation.RootAssemblyBasisInputWindowsWork
public import SpectralRegularisation.Implementation.RootAssemblyBasisFileImportWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyBasisFile
open DeterministicSpectralRegularisation NLARootAssemblyBasisWrite NLARootAssemblyPaddedBasis NLAMatrixMemoryRefinement NLABalancedRecoveryStageSequence

def prepareChildInputs:=sequenceProgram (prepareChild false (key 2)) (prepareChild true (key 3))
def childCost (n d:ℕ):=(8*(n*n)+d*(12*d+16)+63)+1+(8*(n*n)+d*(12*d+16)+63)
def childInputs {m d n:ℕ} (q:Fin m ⊕ Fin d ≃ Fin n) (U V:CMatrix d) (M:File n):File n:=
  Function.update (Function.update M 2 (trailing q U)) 3 (trailing q V)

theorem read_lower_order {n base k:ℕ} (s f:MachineState) (p:ℕ) (room:p+2*(k*k)≤base)
    (fr:∀ z,External n base z → f.memory z=s.memory z):
    readMatrix f.memory p k=readMatrix s.memory p k:=by
  apply NLAPolynomialMatrixPointMemory.readMatrix_congr
  intro z lo hi
  rw [Nat.mul_assoc] at hi
  exact fr _ (Or.inl (by omega))

theorem prepare_child_inputs {m d n base:ℕ} (s:MachineState) (layout:Layout n base s)
    (child:s.indices 114013=d) (size:m+d=n)
    (q:Fin m ⊕ Fin d ≃ Fin n) (low:∀ i:Fin m,(q (.inl i)).val=i.val) (high:∀ i:Fin d,(q (.inr i)).val=m+i.val)
    (space:∀ b,childBasisAddress b d (s.indices 150100)+d*(2*d)≤base):
    let U:=readMatrix s.memory (childBasisAddress false d (s.indices 150100)) d
    let V:=readMatrix s.memory (childBasisAddress true d (s.indices 150100)) d
    InputFrom n base prepareChildInputs (childCost n d) s (childInputs q U V (contents n base s)):=by
  intro U V
  apply input_then layout (child_input false 2 s layout child size q low high (space false))
  intro g setup first idx mem
  have gd:g.indices 114013=d:=(idx _ (by decide) (by decide)).trans child
  have gp:g.indices 150100=s.indices 150100:=idx _ (by decide) (by decide)
  have read:=read_lower_order s g (k:=d) (childBasisAddress true d (s.indices 150100))
      (by have fit:=space true;simpa only [Nat.mul_left_comm d 2 d] using fit) mem
  have next:=child_input true 3 g setup gd size q low high (by rw [gp];exact space true)
  rw [first,gp,read] at next
  exact next

end NLARootAssemblyBasisFile
end
