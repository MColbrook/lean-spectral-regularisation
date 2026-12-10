module


public import SpectralRegularisation.Implementation.RootAssemblyBasisInputWindowsWork
public import SpectralRegularisation.Implementation.RootAssemblyBasisFileTransposeWork
public import SpectralRegularisation.Implementation.RootAssemblyBasisFileCopyWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyBasisFile
open DeterministicSpectralRegularisation NLARootAssemblyBasisWrite NLARootAssemblyPaddedBasis NLAMatrixMemoryRefinement NLABalancedRecoveryStageSequence

def InputRuns (n base d:ℕ) (P:Program) (cost:ℕ) (A:File n→File n):Prop:=
  ∀ s:MachineState,Layout n base s → s.indices 114013=d → InputFrom n base P cost s (A (contents n base s))

theorem input_runs {n base d cap:ℕ} {P:Program} {A:File n→File n} (run:Runs n base P cap A):
    InputRuns n base d P cap A:=fun s cfg _=>input_from (from_runs run s cfg)

theorem input_compose {n base d u v:ℕ} {P Q:Program} {A B:File n→File n}
    (one:InputRuns n base d P u A) (two:InputRuns n base d Q v B):
    InputRuns n base d (sequenceProgram P Q) (u+1+v) (B ∘ A):=by
  intro s cfg child
  apply input_then cfg (one s cfg child)
  intro g setup first idx mem
  have gd:g.indices 114013=d:=(idx _ (by decide) (by decide)).trans child
  have next:=two g setup gd
  rw [first] at next
  exact next

def cropped {m d n:ℕ} (q:Fin m ⊕ Fin d ≃ Fin n) (a b:Cell) (M:File n):File n:=
  Function.update M b (leading q (M a))

def cropBoth:Program:=sequenceProgram (prepareRetained (key 21) (key 25)) (prepareRetained (key 24) (key 26))
def copyBoth:Program:=sequenceProgram (move (25:Cell) 0) (move (26:Cell) 1)
def prepareRetainedInputs:Program:=sequenceProgram (transposeAt (key 23) (key 24)) (sequenceProgram cropBoth copyBoth)
def selectedInputs {m d n:ℕ} (q:Fin m ⊕ Fin d ≃ Fin n):File n→File n:=
  ((assign 26 1 ∘ assign 25 0) ∘ (cropped q 24 26 ∘ cropped q 21 25)) ∘ transposed 23 24
def retainedCost (n m:ℕ):=(6+NLAOrdinaryRectangularTransposeProgram.transposeClock n n)+1+
  ((8*(n*n)+m*(12*m+16)+57+1+(8*(n*n)+m*(12*m+16)+57))+1+((12*(n*n)+13)+1+(12*(n*n)+13)))

theorem prepare_retained_inputs {m d n:ℕ} (base:ℕ) (hn:0<n) (size:m+d=n)
    (q:Fin m ⊕ Fin d ≃ Fin n) (low:∀ i:Fin m,(q (.inl i)).val=i.val) (high:∀ i:Fin d,(q (.inr i)).val=m+i.val):
    InputRuns n base d prepareRetainedInputs (retainedCost n m) (selectedInputs q):=by
  have crop (a b:Cell) (ab:a<b):InputRuns n base d (prepareRetained (key a) (key b)) (8*(n*n)+m*(12*m+16)+57) (cropped q a b):=
    fun s cfg dim=>retained_input a b s cfg dim size ab q low high
  exact input_compose (input_runs (transpose_runs n base 23 24 (by decide) hn))
    (input_compose (input_compose (crop 21 25 (by decide)) (crop 24 26 (by decide)))
      (input_compose (input_runs (move_runs n base 25 0 (by decide))) (input_runs (move_runs n base 26 1 (by decide)))))

theorem selected_fields {m d n:ℕ} (q:Fin m ⊕ Fin d ≃ Fin n) (M:File n):
    selectedInputs q M 0=leading q (M 21) ∧ selectedInputs q M 1=leading q (M 23).transpose:=by
  constructor <;> first | rfl | (ext i j <;> norm_num [selectedInputs,assign,cropped,transposed,Function.update_apply])

end NLARootAssemblyBasisFile
end
