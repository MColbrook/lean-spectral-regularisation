module

public import SpectralRegularisation.Implementation.RootBatchFastExactHeadWork
public import SpectralRegularisation.Implementation.RootBatchExactHeadEnergyLoopWork
public import SpectralRegularisation.Implementation.RootBatchExactHeadEnergyRoutingWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 23000
namespace NLARootBatch.ExactHead
open Matrix DeterministicSpectralRegularisation NLARootGeneralAuxiliaryProduct NLAFFTClientCauchyDenseCanonicalData
  NLAFFTClientResolventStoredSourceData NLAFFTClientCauchyDenseTailData NLABalancedRecoveryStageSequence NLANaturalIndexCode NLARootMixedQR
def headSquares (n d:ℕ) (R:CMatrix n) (Y:CMatrix n) (size:d≤n) (j:Fin n):ℝ:=
  ∑ i:Fin d,Complex.normSq ((R*Y) ⟨i.val,i.isLt.trans_le size⟩ j)
def headSquareScan:=sequenceProgram (program setupEnergy) (sequenceProgram energyLoop (program finishEnergy))
def headSquareProgram {q Rk:ℕ} (sch:NLAFixedRankMatrix.Scheme q Rk):=sequenceProgram (wholeProgram 32 sch) headSquareScan
theorem square_actual_rows {n d:ℕ} (Y:Matrix (Fin n) (Fin d) ℂ) (a:MachineState) (pc:a.pc=0) (cnt:a.indices 0=n) (dim:a.indices 1=d)
    (out:ℕ) (base:a.indices 15=out) (top:a.indices 16=out+2*(n*d))
    (word:∀ (j:Fin n) (i:Fin d),NLAPolynomialDegree.readComplex a.memory out (j.val*d+i.val)=Y j i):
    ∃ t f,execute headSquareScan t a=some f ∧ Halted headSquareScan f ∧ t≤n*(10*d+19)+11 ∧
      f.indices 187403=out+2*(n*d) ∧ f.indices 31=out+2*(n*d)+n ∧
      (∀ j:Fin n,f.memory (f.indices 187403+j.val)=∑ i:Fin d,Complex.normSq (Y j i)) ∧
      (∀ x,x<out+2*(n*d) → f.memory x=a.memory x) ∧ ∀ k,106<k → k<187400 ∨ 187406<k → f.indices k=a.indices k:=by
  obtain ⟨b,route,hb,mem,reg,ctl,keep⟩:=route_head_inputs a pc
  let c:={b with pc:=0}
  have d0:c.indices 187401=d:=ctl.width.trans dim
  have n0:c.indices 187400=n:=ctl.count.trans cnt
  have o0:c.indices 187402=out:=ctl.input.trans base
  have e0:c.indices 187403=out+2*(n*d):=ctl.dest.trans top
  have cm:c.memory=a.memory:=mem
  obtain ⟨v,h,go,stop,tariff,H⟩:=all_head_energies c rfl n d n0 d0 ctl.start ctl.one (by rw [o0,e0])
  obtain ⟨f,finish,hf,fm,fr,ix⟩:=publish_energy_front {h with pc:=0} rfl
  have endH:h.indices 187403=out+2*(n*d):=(H.idx _ (by decide) (by decide) (by decide)).trans e0
  have nH:h.indices 187400=n:=(H.idx _ (by decide) (by decide) (by decide)).trans n0
  have ff:f.indices 187403=out+2*(n*d):=(ix _ (by decide)).trans endH
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ route hb (execute_sequence _ _ _ _ _ _ _ go stop finish),
    halted_sequence _ _ _ (halted_sequence _ _ _ hf),by omega,ff,?_,?_,?_,?_⟩
  · change f.indices 31=_;change f.indices 31=h.indices 187403+h.indices 187400 at fr;rw [fr,endH,nH]
  · intro j;change f.memory (f.indices 187403+j.val)=_;rw [ff,←e0,fm]
    change h.memory (c.indices 187403+j.val)=_;rw [H.words _ j.isLt]
    unfold rowEnergy;rw [cm,o0,d0]
    apply word_energy_eq_sum
    · intro i;have w:=congrArg Complex.re (word j i)
      simpa [NLAPolynomialDegree.readComplex,Nat.mul_add,Nat.add_assoc] using w
    · intro i;have w:=congrArg Complex.im (word j i)
      simpa [NLAPolynomialDegree.readComplex,Nat.mul_add,Nat.add_assoc] using w
  · intro x hx;change f.memory x=_;rw [fm];change h.memory x=_;rw [H.frame _ (Or.inl (e0.symm ▸ hx)),cm]
  · intro k hi range;exact (ix k (by omega)).trans ((H.idx k hi (by omega) (by omega)).trans (keep k (by omega) (by omega)))
theorem exact_head_squares {q Rk n w d:ℕ} (sch:NLAFixedRankMatrix.Scheme q Rk) (hq:2≤q)
    (poles targets:Fin n→ℂ) (A:Matrix (Fin n) (Fin w) ℂ) (C:Matrix (Fin w) (Fin n) ℂ) (R:CMatrix n)
    (valid:d≤n) (pi:Function.Injective poles) (ti:Function.Injective targets) (apart:∀ j i,targets j≠poles i)
    (t:MachineState) (pc:t.pc=0) (a b u v rhs out base:ℕ) (args:Args n w d a b u v rhs out base t)
    (live:NLACauchyDenseDomain.SourcesBefore n w d a b u v rhs out base)
    (ta:vectorWords n t.memory a=targets) (la:vectorWords n t.memory b=poles)
    (left:rawMatrix t.memory u n w=C.transpose) (right:rawMatrix t.memory v w n=A.transpose)
    (dense:rawMatrix t.memory rhs n d=(headRows R d valid).transpose):
    ∃ ticks f,execute (headSquareProgram sch) ticks t=some f ∧ Halted (headSquareProgram sch) f ∧
      ticks≤wholeClock 32 q Rk n w d base+n*(10*d+19)+12 ∧ f.indices 187403=out+2*(n*d) ∧
      f.indices 31=out+2*(n*d)+n ∧ (∀ j:Fin n,f.memory (f.indices 187403+j.val)=headSquares n d R (coordinates poles targets A C) valid j) ∧
      (∀ x,x<out → x<base → f.memory x=t.memory x) ∧ ∀ k,51000≤k → k<187400 ∨ 187406<k → f.indices k=t.indices k:=by
  obtain ⟨T,g,head,hg,τ,H,words⟩:=physical_exact_head sch hq poles targets A C R valid pi ti apart t pc a b u v rhs out base args live ta la left right dense
  obtain ⟨U,f,scan,hf,σ,ptr,top,sq,mem,idx⟩:=square_actual_rows (fun j i=>(R*coordinates poles targets A C) ⟨i.val,i.isLt.trans_le valid⟩ j)
    {g with pc:=0} rfl H.count H.width out H.outputBase H.outputEnd words
  exact ⟨_,_,execute_sequence _ _ _ _ _ _ _ head hg scan,halted_sequence _ _ _ hf,by omega,ptr,top,sq,
    fun x hx hb=>(mem x (by omega)).trans (H.memory x hb (Or.inl hx)),fun k hi gap=>(idx k (by omega) gap).trans (H.indices k hi)⟩
end NLARootBatch.ExactHead
end
