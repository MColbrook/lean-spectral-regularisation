module

public import SpectralRegularisation.Implementation.RootBatchReferenceCellValidityWork
public import SpectralRegularisation.Implementation.RootBatchReferenceCellSliceMeaningWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence

def lookupCode (h:ℕ) (I:GridKey):ℤ:=by classical exact if inGrid h I then cellCode h I else -1
theorem lookup_code_cut (h:ℕ) (I:GridKey):
    (lookupCode h I:ℝ)+1≤(2:ℝ)^h*(2:ℝ)^h:=by
  classical
  by_cases inside:inGrid h I
  · simpa [lookupCode,inside] using cell_key_under_sentinel inside
  · simp [lookupCode,inside] <;> positivity

theorem lookup_code_matches {n:ℕ} (x:Fin n→ℂ) (h:ℕ) (I:GridKey) (j:Fin n) (rad:∀ i,‖x i‖≤2):
    paddedCellKeys x h j.val=(lookupCode h I:ℝ) ↔ sourceKey (cellWidth h) (x (spatialPermutation x h j))=I:=by
  classical
  by_cases inside:inGrid h I
  · simpa [lookupCode,inside] using sorted_key_matches x h I j rad inside
  · have other:=source_key_in_grid h (x (spatialPermutation x h j)) (rad _)
    have ne:sourceKey (cellWidth h) (x (spatialPermutation x h j))≠I:=by intro eq;rw [eq] at other;exact inside other
    have lo:= (spatial_code_bounds other).1
    unfold spatialCode at lo
    have nn:0≤cellCode h (sourceKey (cellWidth h) (x (spatialPermutation x h j))):=by omega
    have nr:(0:ℝ)≤paddedCellKeys x h j.val:=by rw [(spatial_sorted_fields x h j).1];exact_mod_cast nn
    have no:paddedCellKeys x h j.val≠(-1:ℝ):=by linarith
    simp [lookupCode,inside,ne,no]

def finishLookupCode:Program:=[.indexLiteral 190494 0 1,.indexBranchLT 190494 190493 2 4,
  .mul 190361 190440 190368 3,.add 190361 190361 190441 5,.literal 190361 (-1) 5,.halt]
def lookupCodeState (s:MachineState) (good:Bool):MachineState:=
  let prod:=s.registers 190440*s.registers 190368
  let reg:=if good then Function.update (Function.update s.registers 190361 prod) 190361 (prod+s.registers 190441)
    else Function.update s.registers 190361 (-1)
  {s with pc:=5,indices:=Function.update s.indices 190494 0,registers:=reg}
def makeLookupCode:=sequenceProgram cellValidity finishLookupCode

theorem make_lookup_code (a:MachineState) (pc:a.pc=0) (I:GridKey) (h:ℕ)
    (R:a.registers 190368=(2:ℝ)^h) (x:a.registers 190440=(I.1:ℝ)) (y:a.registers 190441=(I.2:ℝ)):
    ∃ t f,execute makeLookupCode t a=some f ∧ Halted makeLookupCode f ∧ t≤12 ∧
      f.registers 190361=(lookupCode h I:ℝ) ∧ f.memory=a.memory ∧
      (∀ k,k≠190493 → k≠190494 → f.indices k=a.indices k) ∧ ∀ k,k≠190493 → k≠190361 → f.registers k=a.registers k:=by
  classical
  obtain ⟨u,b,chk,hb,uc,flag01,bit,mem,ix,rx⟩:=cell_validity a pc I h R x y
  let e:={b with pc:=0}
  have xx:e.registers 190440=(I.1:ℝ):=(rx 190440 (by decide)).trans x
  have yy:e.registers 190441=(I.2:ℝ):=(rx 190441 (by decide)).trans y
  have rr:e.registers 190368=(2:ℝ)^h:=(rx 190368 (by decide)).trans R
  have finish:∃ v f,execute finishLookupCode v e=some f ∧ Halted finishLookupCode f ∧ v≤4 ∧
      f.registers 190361=(lookupCode h I:ℝ) ∧ f.memory=e.memory ∧
      (∀ k,k≠190494 → f.indices k=e.indices k) ∧ ∀ k,k≠190361 → f.registers k=e.registers k:=by
    by_cases good:inGrid h I
    · have one:e.indices 190493=1:=flag01.mpr good
      refine ⟨4,lookupCodeState e true,?_,rfl,le_rfl,?_,rfl,?_,?_⟩
      · simp [execute,step,finishLookupCode,lookupCodeState,show e.pc=0 from rfl,one,Function.update_apply]
      · simp [lookupCodeState,lookupCode,good,cellCode,xx,yy,rr]
      · intro k h0;simp [lookupCodeState,Function.update_apply,h0]
      · intro k h0;simp [lookupCodeState,Function.update_apply,h0]
    · have zero:e.indices 190493=0:=bit.resolve_right (fun eq=>good (flag01.mp eq))
      refine ⟨3,lookupCodeState e false,?_,rfl,by decide,?_,rfl,?_,?_⟩
      · simp [execute,step,finishLookupCode,lookupCodeState,show e.pc=0 from rfl,zero,Function.update_apply]
      · simp [lookupCodeState,lookupCode,good]
      · intro k h0;simp [lookupCodeState,Function.update_apply,h0]
      · intro k h0;simp [lookupCodeState,Function.update_apply,h0]
  obtain ⟨v,f,ex,hf,vc,code,fm,fi,fr⟩:=finish
  exact ⟨_,_,execute_sequence _ _ _ _ _ _ _ chk hb ex,halted_sequence _ _ _ hf,by omega,code,fm.trans mem,
    fun k q p=>(fi k p).trans (ix k q p),fun k q p=>(fr k p).trans (rx k q)⟩
end NLARootBatch.MomentGeometry
end
