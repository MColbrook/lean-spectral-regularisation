module

public import SpectralRegularisation.Implementation.RootBatchQRUpdateFourWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
def qrAdvanceRank : Program:=[.indexLiteral 178098 1 1,.indexAdd 178101 178101 178098 2,.mul 178144 178144 178102 3,.halt]
def qrAdvanced (a : MachineState):MachineState:=
  {a with
    pc:=3
    indices:=Function.update (Function.update a.indices 178098 1) 178101 (a.indices 178101+1)
    registers:=Function.update a.registers 178144 (a.registers 178144*a.registers 178102)}
theorem qr_advance_rank (a : MachineState) (pc : a.pc=0):
    execute qrAdvanceRank 3 a=some (qrAdvanced a) ∧ Halted qrAdvanceRank (qrAdvanced a):=by
  exact ⟨by simp [execute,step,qrAdvanced,qrAdvanceRank,pc],rfl⟩
def qrAdvanceBank:=sequenceProgram (qrPlaneSequence qrFourPlanes) qrAdvanceRank
theorem advance_qr_bank {N j b B : ℕ} (a : MachineState) (pc : a.pc=0) (mat : Bool→Bool→ℕ→ℕ→ℝ)
    (book : QRAppendSet a N j b B mat) (primalPower : a.registers 178134=((2^(26*(8*b)):ℕ):ℝ)^N)
    (entries : ∀ adj imag,∀ i,i<(if adj then j+1 else N) → ∀ k,k<(if adj then N else j+1) → |mat adj imag i k|≤1):
    ∃ t f,execute qrAdvanceBank t a=some f ∧ Halted qrAdvanceBank f ∧
      t≤4*(N*(7*(26*(8*b))+26)+13*N+30)+4 ∧ f.indices 178101=j+1 ∧
      (∀ adj,QRTableSource f adj N (j+1) b (mat adj)) ∧ QRPlanePlacement f N B ∧ f.indices 31=a.indices 31 ∧
      (∀ x,x<a.indices 31 → (x<B ∨ B+8*N≤x) → f.memory x=a.memory x) ∧
      (∀ k,178100≤k → k≠178101 → f.indices k=a.indices k) ∧
      (∀ k,178100≤k → k≠178144 → f.registers k=a.registers k):=by
  obtain ⟨t,g,go,hh,ct,tables,cap,ix,re,old⟩:=append_all_qr_planes a pc mat book
  let c:={g with pc:=0}
  obtain ⟨commit,hc⟩:=qr_advance_rank c rfl
  let f:=qrAdvanced c
  have mem : f.memory=g.memory:=rfl
  have high (k : ℕ) (hk : 178100≤k) (ne : k≠178101) : f.indices k=a.indices k:=by
    have small : k≠178098:=by omega
    change (qrAdvanced c).indices k=_;simp only [qrAdvanced,Function.update_of_ne ne,Function.update_of_ne small];exact ix k hk
  have regs (k : ℕ) (hk : 178100≤k) (ne : k≠178144) : f.registers k=a.registers k:=by
    change (qrAdvanced c).registers k=_;simp only [qrAdvanced,Function.update_of_ne ne];exact re k hk
  have rank : f.indices 178101=j+1:=by change g.indices 178101+1=_;rw [ix _ (by decide),book.rank]
  have top : f.indices 31=a.indices 31:=by change (qrAdvanced c).indices 31=_;simp only [qrAdvanced,Function.update_of_ne (by decide : 31≠178098),Function.update_of_ne (by decide : 31≠178101)];exact cap
  have ptr (ad imag ex : Bool) : f.indices (qrSlicePort ad imag ex)=a.indices (qrSlicePort ad imag ex):=by
    apply high <;> cases ad <;> cases imag <;> cases ex <;> decide
  have place : QRPlanePlacement f N B:=⟨fun x y z=>(ptr x y z).trans (book.placement.pointers x y z),top ▸ book.placement.room⟩
  have pwr : f.registers 178144=((2^(26*(8*b)):ℕ):ℝ)^(j+1):=by
    change g.registers 178144*g.registers 178102=_
    rw [re _ (by decide),re _ (by decide),book.pow,book.radix,pow_succ]
  have len:=book.less
  have after (ad : Bool) : QRTableSource f ad N (j+1) b (mat ad):=by
    refine ⟨(high _ (by decide) (by decide)).trans book.dim,rank,len,book.pos,book.budget,(high _ (by decide) (by decide)).trans book.bits,
      (regs _ (by decide) (by decide)).trans book.mesh,(regs _ (by decide) (by decide)).trans book.shift,(regs _ (by decide) (by decide)).trans book.radix,?_,entries ad,?_,?_,?_⟩
    · cases ad
      · exact (regs 178134 (by decide) (by decide)).trans primalPower
      · exact pwr
    · intro p;cases ad
      · exact le_trans (by omega : f.indices (qrSlicePort false p true)+(j+1)≤f.indices (qrSlicePort false p true)+N) ((place.span false p true).trans place.room)
      · exact (place.span true p false).trans place.room
    · intro p;cases ad
      · exact (place.span false p false).trans place.room
      · exact le_trans (by omega : f.indices (qrSlicePort true p true)+(j+1)≤f.indices (qrSlicePort true p true)+N) ((place.span true p true).trans place.room)
    · intro p
      have ex:=ptr ad p true;have ac:=ptr ad p false
      change f.indices (qrExtra ad p)=a.indices (qrExtra ad p) at ex
      change f.indices (qrActive ad p)=a.indices (qrActive ad p) at ac
      have tab : planeResident ad (26*(8*b)) N (j+1) (groupMantissa (8*b):ℤ) (qrEntryInt b (mat ad) p)
          (f.indices (qrExtra ad p)) (f.indices (qrActive ad p)) f.memory:=by rw [ex,ac,mem];exact tables (ad,p)
      cases ad <;> exact tab
  exact ⟨_,_,execute_sequence _ _ _ _ _ _ _ go hh commit,halted_sequence _ _ _ hc,by omega,rank,fun ad=>
    ⟨(after ad).dim,(after ad).rank,(after ad).small,(after ad).positive,(after ad).budget,(after ad).bits,(after ad).mesh,(after ad).shift,
      (after ad).radix,(after ad).power,(after ad).entries,(after ad).cols,(after ad).biases,(after ad).stored⟩,
      ⟨place.pointers,place.room⟩,top,old,high,regs⟩
end NLARootBatch.Packed
end
