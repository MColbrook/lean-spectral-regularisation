module

public import SpectralRegularisation.Implementation.RootAssemblyCurrentBasisProductsWork
public import SpectralRegularisation.Implementation.RootAssemblyCurrentSpectrumWriteWork
public import SpectralRegularisation.Implementation.RootAssemblyLiteralJointBoundsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000
namespace NLARootAssemblyGridOrigin
open DeterministicSpectralRegularisation Matrix NLABalancedRecoveryStageSequence NLARootLocalStagePotential
  NLARootAssemblyPrivateArena NLARootAssemblyChildReceiver NLARootAssemblyPrivateDescent NLARootAssemblyPrivateReturn
  NLARootAssemblyFirstStop NLARootLiteralFirstSelection NLARootAssemblySpectrumWrite NLARootAssemblyRetainedCollection
open NLARootAssemblyBasisWrite NLAMatrixMemoryRefinement
open scoped Matrix.Norms.L2Operator

def correctedBasisPreparation:=sequenceProgram (instructions 0 0 writeSpectrum) (instructions 0 0 bothBases)

/-- The two fixed ordinary programs install the full ordered spectrum and
the two current basis products, starting from the actual shifted parent. -/
theorem current_basis_preparation {n m:ℕ} (hm:m≤n) (len:ℕ) (A:CMatrix n) (sel par f shifted:MachineState)
    (e:Fin m ↪ Fin n) (mono:StrictMono e) (cutoff:∀ i:Fin n,(∃ k,e k=i) ↔ scoreWord sel i≤(sel.registers 114001)^2)
    (part:m+sel.indices 114013=n) (nodeSpan:sel.indices 120004+2*n≤sel.indices 31)
    (xspan:sel.indices 120002+2*(n*n)≤sel.indices 31) (wspan:sel.indices 120003+2*(n*n)≤sel.indices 31)
    (count:(NLARootAssemblyRetainedLabels.labels (values n (sel.indices 114011) sel) ((sel.registers 114001)^2) n).length+sel.indices 114013=n)
    (access:Access n m par (viewpoint len f)) (carry:BasisCarried n sel (viewpoint len f))
    (tr:Transport len f shifted) (cursor:(viewpoint len f).indices 31=(viewpoint len f).indices 150100+words (n-m))
    (q:(viewpoint len shifted).registers 114001=(viewpoint len f).registers 114001):
    let d:=n-m
    let z:ℂ:=⟨shifted.registers (bank 0 8),shifted.registers (bank 0 13)⟩
    let o:=assembledOutput hm A sel par e (response 0 len d f) z
    ∃ (c h:ℕ) (last:MachineState),
      execute correctedBasisPreparation (3*c+1+3*h) {shifted with pc:=0}=some last ∧ Halted correctedBasisPreparation last ∧
      c≤15*n+14*d+49 ∧ h≤100*(n+1)^3+32 ∧ BasisSelection n sel (viewpoint len last) ∧
      last.registers (bank 0 8)=shifted.registers (bank 0 8) ∧ last.registers (bank 0 13)=shifted.registers (bank 0 13) ∧
      NeededTransport len f last ∧ (viewpoint len last).indices 150136=basisBase n d ((viewpoint len f).indices 150100) ∧
      (viewpoint len last).indices 150137=basisBase n d ((viewpoint len f).indices 150100)+2*(n*n) ∧
      basisProductAt n len 150136 last=readMatrix par.memory (par.indices 91064) n*matrix n sel 120002 ∧
      basisProductAt n len 150137 last=matrix n sel 120003*readMatrix par.memory (par.indices 91063) n ∧
      (∀ i:Fin n,readComplex (viewpoint len last).memory (NLARootAssemblySpectrumWrite.base n d ((viewpoint len f).indices 150100)) i.val=o.eigenvalues i) :=by
  intro d z o
  obtain ⟨c,w,ew,hw,cc,tw,re,im,parentValues,childValues⟩:=current_private_spectrum len sel f shifted nodeSpan count part e mono cutoff carry.toCarried tr cursor q
  let wp:=w
  have trw:Transport len f wp:=⟨tw.offset,tw.stride,tw.indices,tw.memory⟩
  obtain ⟨h,last,eb,hb,cb,trb,yp,zp,ym,zm,frame,reg⟩:=current_private_bases len sel par f wp xspan wspan access carry trw cursor
  have full:=execute_sequence (instructions 0 0 writeSpectrum) (instructions 0 0 bothBases) {shifted with pc:=0} w last _ _ ew hw eb
  let addr:=NLARootAssemblySpectrumWrite.base n d ((viewpoint len f).indices 150100)
  have read (k:Fin n):readComplex (viewpoint len last).memory addr k.val=readComplex (viewpoint len w).memory addr k.val:=by
    have low (j:ℕ) (hj:j<2*n):(viewpoint len last).memory (addr+j)=(viewpoint len w).memory (addr+j):=by
      apply frame;left;change addr+j<addr+2*n;omega
    have lt:=k.isLt
    exact congrArg₂ Complex.mk (low _ (by omega)) (by simpa [Nat.add_assoc] using low (2*k.val+1) (by omega))
  have cuts:(viewpoint len wp).registers 114001=sel.registers 114001:=
    (spectrum_preserves_cutoff _ _ _ ew).trans (q.trans carry.cutoff)
  obtain ⟨scorePtr,dimPtr⟩:=basis_selector_indices wp last _ eb
  have sc:(viewpoint len last).indices 114011=sel.indices 114011:=
    scorePtr.trans ((trw.indices _ (by decide) (by decide)).trans carry.scores)
  have nn:(viewpoint len last).indices 150082=n:=
    dimPtr.trans ((trw.indices _ (by decide) (by decide)).trans carry.saved)
  have scoreEnd:sel.indices 114011+2*n≤protectedEnd n sel:=by
    unfold protectedEnd NLARootAssemblyRetainedCollection.destBase;omega
  have before:(viewpoint len f).indices 31≤(viewpoint len last).indices 150136:=by
    rw [yp,cursor]
    change (viewpoint len f).indices 150100+words (n-m) ≤ (viewpoint len f).indices 150100+words (n-m)+4*(n*n)+2*n
    exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have selected:BasisSelection n sel (viewpoint len last):=by
    refine ⟨nn,(reg 114001 (by decide)).trans cuts,?_,?_⟩
    · intro k
      rw [sc]
      have h:(sel.indices 114011+2*k.val)<protectedEnd n sel:=by have hk:=k.isLt;omega
      exact (trb.memory _ (h.trans_le carry.frontier)).trans (carry.protectedMemory _ h)
    · rw [sc]
      exact scoreEnd.trans (carry.frontier.trans before)
  refine ⟨c,h,_,full,halted_sequence _ _ _ hb,cc,cb,?_,(reg 8 (by decide)).trans re,(reg 13 (by decide)).trans im,
    ⟨trb.offset,trb.stride,trb.indices,trb.memory⟩,yp,zp,ym,zm,?_⟩
  · exact ⟨selected.dimension,selected.cutoff,selected.scores,selected.room⟩
  · intro i
    exact (read i).trans (spectrum_in_original_order hm A sel par e _ z _ addr parentValues childValues i)
end NLARootAssemblyGridOrigin
end
