module

public import SpectralRegularisation.Implementation.RootBatchQRRestartBankWork
public import SpectralRegularisation.Implementation.RootBatchQRCompleteReplayWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANodewiseQuotient

def qrRebuildAtPrecision:=sequenceProgram qrRestartBank qrReplayPrefix

theorem rebuild_at_precision {N b B m : ℕ} (a : MachineState) (pc : a.pc=0) (mat : Bool→Bool→ℕ→ℕ→ℝ)
    (limit : a.indices 178170=m) (dim : a.indices 178100=N) (bits : a.indices 178103=b)
    (positive : 1≤N) (budget : (2*N)^4≤2^b) (place : QRPlanePlacement a N B) (inputs : QRReplayInputs a N m B mat) :
    ∃ t f,execute qrRebuildAtPrecision t a=some f ∧ Halted qrRebuildAtPrecision f ∧
      t≤m*(qrReplayCost N b+2)+(40*N+12*b+102) ∧
      (∀ adj,QRTableSource f adj N m b (mat adj)) ∧ QRPlanePlacement f N B ∧
      f.indices 31=a.indices 31+2*N*m ∧
      (∀ x,x<a.indices 31 → (x<B ∨ B+8*N≤x) → f.memory x=a.memory x) ∧
      f.indices 178110=a.indices 178110 ∧ f.indices 178111=a.indices 178111 ∧ f.indices 178103=b ∧
      (∀ k,178162≤k → k<178210 → f.indices k=a.indices k) ∧
      ∀ k,178214≤k → f.indices k=a.indices k:=by
  obtain ⟨u,g,reset,hr,ct,tab,loc,top,words,ports,big⟩:=restart_qr_bank a pc dim bits positive budget place mat
  let c:={g with pc:=0}
  have qbase : c.indices 178110=a.indices 178110:=ports _ (by decide) (by decide)
  have eqbase (j : ℕ) : qrDenseColumnBase c N j=qrDenseColumnBase a N j:=by simp only [qrDenseColumnBase,qbase]
  have valid : QRReplayInputs c N m B mat:=by
    refine ⟨inputs.limit,qbase ▸ inputs.afterBank,?_,?_,inputs.bounded⟩
    · intro j jlt;change qrDenseColumnBase c N j+2*N≤g.indices 31;rw [eqbase,top];exact inputs.span j jlt
    · intro j jlt adj imag i hi
      have start : B+8*N≤qrDenseColumnBase a N j:=by unfold qrDenseColumnBase;have h:=inputs.afterBank;omega
      have word : complexWord c.memory (qrDenseColumnBase c N j+2*i)=complexWord a.memory (qrDenseColumnBase a N j+2*i):=by
        rw [eqbase];change complexWord g.memory _=_;unfold complexWord
        rw [words _ (Or.inr (by omega)),words _ (Or.inr (by omega))]
      rw [word];exact inputs.source j jlt adj imag i hi
  have beginTab (adj : Bool) : QRTableSource c adj N 0 b (mat adj):=⟨(tab adj).dim,(tab adj).rank,(tab adj).small,(tab adj).positive,
    (tab adj).budget,(tab adj).bits,(tab adj).mesh,(tab adj).shift,(tab adj).radix,(tab adj).power,(tab adj).entries,
    (tab adj).cols,(tab adj).biases,(tab adj).stored⟩
  obtain ⟨v,f,loop,hh,vt,last⟩:=replay_qr_prefix c rfl mat ((ports _ (by decide) (by decide)).trans limit)
    beginTab ⟨loc.pointers,loc.room⟩ valid
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ reset hr loop,halted_sequence _ _ _ hh,by omega,?_,
    ⟨last.placement.pointers,last.placement.room⟩,?_,?_,last.qbase.trans qbase,last.rbase.trans (ports _ (by decide) (by decide)),
    last.bits.trans ((ports _ (by decide) (by decide)).trans bits),?_,?_⟩
  · intro adj;exact ⟨(last.bank adj).dim,(last.bank adj).rank,(last.bank adj).small,(last.bank adj).positive,
      (last.bank adj).budget,(last.bank adj).bits,(last.bank adj).mesh,(last.bank adj).shift,(last.bank adj).radix,
      (last.bank adj).power,(last.bank adj).entries,(last.bank adj).cols,(last.bank adj).biases,(last.bank adj).stored⟩
  · change f.indices 31=_;rw [last.frontier];change g.indices 31+_= _;rw [top]
  · intro x hx out;exact (last.before x (by change x<g.indices 31;omega) out).trans (words x out)
  · intro k lo hi;exact (last.high _ lo).trans (ports _ (by omega) hi)
  · intro k hk;exact (last.high _ (by omega)).trans (big _ hk)
end NLARootBatch.Packed
end
