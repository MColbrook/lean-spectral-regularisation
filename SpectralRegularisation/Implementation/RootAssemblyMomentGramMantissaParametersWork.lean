module

public import SpectralRegularisation.Implementation.RootAssemblyMomentGramCacheBitsWork
public import SpectralRegularisation.Implementation.RootBatchQRSignPrecisionFieldsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootBatch.Packed NLABalancedRecoveryStageSequence
def gramMantissaLayout:List Assignment:=[.literal 187469 0,.literal 187468 26,
 .sub 187462 180000 185150,.add 187463 186202 187469,.add 178103 187463 187469,.mul 132702 187468 178103]
def gramMantissaSave:Program:=[.copy 187464 132730 1,.copy 187465 132731 2,.copy 187466 132732 3,.halt]
def afterGramMantissaSave (s:MachineState):MachineState:=
  let re:=Function.update s.registers 187464 (s.registers 132730)
  let sh:=Function.update re 187465 (s.registers 132731)
  {s with pc:=3,registers:=Function.update sh 187466 (s.registers 132732)}
def setupMantissas:=sequenceProgram installGramBits (sequenceProgram (program gramMantissaLayout)
  (sequenceProgram signPrecisionFields gramMantissaSave))

theorem mantissa_field_indices {a f:MachineState} {t:ℕ} (go:execute signPrecisionFields t a=some f):
    (∀ i:ℕ, 178216 ≤ i → f.indices i=a.indices i) ∧
    (∀ i:ℕ, 178216 ≤ i → f.registers i=a.registers i):=by
  refine ⟨execute_keeps_large_indices _ _ _ _ _ (by unfold programIndexWritesBelow;decide +kernel) go,
    NLARealRegisterFrames.execute_keeps_large_reals _ _ _ _ _ (by unfold NLARealRegisterFrames.programRealWritesBelow;decide +kernel) go⟩

theorem gram_mantissa_parameters (a:MachineState) (pc:a.pc=0) (n d p:ℕ)
    (dim:a.indices 180000=n) (count:a.indices 185150=d) (request:a.indices 186203=p):
    let b:=momentPackingBits n p
    ∃t f,execute setupMantissas t a=some f ∧ Halted setupMantissas f ∧
      t≤3*Nat.clog 2 (2*n)+9*b+58 ∧ f.indices 187462=n-d ∧ f.indices 187463=b ∧
      f.indices 132702=26*b ∧ f.registers 132730=groupMesh b ∧ f.registers 132731=(groupMantissa b:ℝ) ∧
      f.registers 132732=((2^(26*b):ℕ):ℝ) ∧ f.registers 187464=groupMesh b ∧ f.registers 187465=(groupMantissa b:ℝ) ∧
      f.registers 187466=((2^(26*b):ℕ):ℝ) ∧ f.indices 31=a.indices 31 ∧ f.memory=a.memory ∧
      (∀ i:ℕ, 178216 ≤ i → i∉[186202,186229,187462,187463,187468,187469] → f.indices i=a.indices i) ∧
      (∀ i:ℕ, 178216 ≤ i → i∉[187464,187465,187466] → f.registers i=a.registers i):=by
  intro b
  obtain ⟨s,first,hs,B,old,mem,re,ix⟩:=gram_bits_from_words a pc n p dim request
  let c:MachineState:={s with pc:=0}
  obtain ⟨setup,hc,_⟩:=program_correct gramMantissaLayout c rfl
  let g:MachineState:={run gramMantissaLayout c with pc:=0}
  have n0:c.indices 180000=n:=(ix _ (by decide) (by decide) (by decide)).trans dim
  have d0:c.indices 185150=d:=(ix _ (by decide) (by decide) (by decide)).trans count
  have bits:g.indices 178103=b:=by simp [g,gramMantissaLayout,run,applyAssignment,value,destination,c,B,b]
  have layout:g.indices 187462=n-d ∧ g.indices 187463=b ∧ g.indices 132702=26*b:=by
    simp [g,gramMantissaLayout,run,applyAssignment,value,destination,n0,d0,c,B,b] at n0 d0 ⊢
    simp [n0,d0]
  have gm:g.memory=c.memory:=run_memory _ _
  have gr:g.registers=c.registers:=run_reals _ _
  have gx(i:ℕ)(away:i∉gramMantissaLayout.map destination):g.indices i=c.indices i:=by
    change (run gramMantissaLayout c).indices i=c.indices i
    apply run_index_outside;intro z hz eq;exact away (List.mem_map.mpr ⟨z,hz,eq.symm⟩)
  obtain ⟨u,power,hp,mesh,shift,radix,um,ux,ur⟩:=sign_precision_fields g rfl b bits
  have far:=mantissa_field_indices power
  let uc:MachineState:={u with pc:=0}
  have save:execute gramMantissaSave 3 uc=some (afterGramMantissaSave uc):=by simp [execute,step,gramMantissaSave,afterGramMantissaSave,uc]
  have hh:Halted gramMantissaSave (afterGramMantissaSave uc):=rfl
  have after(i:ℕ)(keep:i∉[187464,187465,187466]):(afterGramMantissaSave uc).registers i=u.registers i:=by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at keep
    rcases keep with ⟨h1,h2,h3⟩
    simp [afterGramMantissaSave,uc,Function.update_of_ne h1,Function.update_of_ne h2,Function.update_of_ne h3]
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ first hs (execute_sequence _ _ _ _ _ _ _ setup hc
    (execute_sequence _ _ _ _ _ _ _ power hp save)),halted_sequence _ _ _ (halted_sequence _ _ _ (halted_sequence _ _ _ hh)),?_,
    (far.1 _ (by decide)).trans layout.1,(far.1 _ (by decide)).trans layout.2.1,(ux _ (by decide)).trans layout.2.2,
    (after _ (by decide)).trans mesh,(after _ (by decide)).trans shift,(after _ (by decide)).trans radix,
    ?_,?_,?_,(ux _ (by decide)).trans ((gx _ (by decide)).trans old),um.trans (gm.trans mem),?_,?_⟩
  · change 3*Nat.clog 2 (2*n)+14+1+(6+1+(9*b+32+1+3))≤_;omega
  · exact mesh
  · exact shift
  · exact radix
  · intro i hi ne;apply (far.1 i hi).trans;apply (gx i _).trans (ix i (by omega) (by simp at ne;omega) (by simp at ne;omega))
    simp [gramMantissaLayout,destination] at ne ⊢;omega
  · intro i hi ne;exact (after i ne).trans ((far.2 i hi).trans ((congrFun gr i).trans (congrFun re i)))
end NLARootBatch.MomentConstruction
end
