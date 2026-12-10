module

public import SpectralRegularisation.Implementation.RootBatchPenaltyBaseDotWork
public import SpectralRegularisation.Implementation.RootBatchPhysicalPhaseAppendWork
public import SpectralRegularisation.Implementation.RootBatchPenaltyHistorySetupWork
public import SpectralRegularisation.Implementation.RootBatchPenaltyPaperPrecisionWork

@[expose] public section

/-! A charged proxy-coefficient caller: initialize the scalar weight,
contract the two packed real outputs, then accumulate the entire retained
history. The returned words approximate the source coefficient to 1/100. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace NLARootBatch.Proxy
open DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootBatch.Log NLABalancedRecoveryStageSequence

def proxyCode := sequenceProgram initialHistory (sequenceProgram baseDot publishedHistory)

theorem physical_proxy (p : Parameters) (E A : CMatrix p.n) (a : MachineState) (pc : a.pc=0)
    (n : a.indices 130800=p.n) (level : a.indices 91010=p.L) (delta : a.registers 90000=p.delta)
    (radius : a.registers 106180=p.radius)
    (r b : Fin p.n→ℝ) (real : ∀ i,r i=∑ j,(A i j).re*atReal p.n (a.indices 130806) a j)
    (imag : ∀ i,b i=∑ j,(A i j).im*atReal p.n (a.indices 130806) a j)
    (rword : ∀ i : Fin p.n,a.memory (a.indices 131150+i.val)=r i)
    (bword : ∀ i : Fin p.n,a.memory (a.indices 131150+p.n+i.val)=b i)
    (hu : ∀ i,|atReal p.n (a.indices 130805) a i|≤1) (hv : ∀ i,|atReal p.n (a.indices 130806) a i|≤1)
    (ere : ∀ i j,|(A i j).re-(E i j).re|≤penaltyMesh p) (eim : ∀ i j,|(A i j).im-(E i j).im|≤penaltyMesh p) :
    ∃ t f,execute proxyCode t a=some f ∧ Halted proxyCode f ∧
      t≤a.indices 130802*(16*p.n+37)+16*p.n+58 ∧ f.memory=a.memory ∧
      ‖published f-coefficient p (proxyMatrix E (a.indices 130801) (a.indices 130802) a.memory)
        (nominalDirection p.n a)‖≤1/100 ∧
      (∀ i,(i<131100 ∨ 131119 < i) → f.indices i=a.indices i) ∧
      (∀ i,(i<131101 ∨ 131147 < i) → f.registers i=a.registers i) := by
  obtain ⟨mid,ei,hi,mi,order,ptr,len,first,stride,lptr,rptr,zero,weight,ii,ri⟩:=history_setup p a pc n level delta radius
  let s:={mid with pc:=0}
  have same (i : ℕ) (h : i<131100 ∨ 131119 < i) : s.indices i=a.indices i:=ii i h
  have sm : s.memory=a.memory:=mi
  have transU : atReal p.n (s.indices 130805) s=atReal p.n (a.indices 130805) a:=by
    funext j;change s.memory (s.indices 130805+j.val)=_;rw [sm,same 130805 (by decide)];rfl
  have transV : atReal p.n (s.indices 130806) s=atReal p.n (a.indices 130806) a:=by
    funext j;change s.memory (s.indices 130806+j.val)=_;rw [sm,same 130806 (by decide)];rfl
  obtain ⟨v,g,eb,hb,cb,base,gv,gm,ib,rb⟩:=base_contraction p A s rfl order weight r b
    (by simpa only [transV] using real) (by simpa only [transV] using imag)
    (by simpa only [sm,same 131150 (by decide)] using rword) (by simpa only [sm,same 131150 (by decide)] using bword)
  let w:={g with pc:=0}
  have wi (i : ℕ) (h : i<131102 ∨ (131109 ≤ i ∧ i≠131113)) : w.indices i=s.indices i:=ib i h
  have wr (i : ℕ) (h : i<131101 ∨ 131112 ≤ i) (p1 : i≠131142) (p2 : i≠131143) (p3 : i≠131145) :
      w.registers i=s.registers i:=rb i h p1 p2 p3
  have wm : w.memory=a.memory:=gm.trans sm
  have wz : csum w=0:=by
    change (⟨w.registers 131120,w.registers 131121⟩:ℂ)=0
    rw [wr 131120 (by decide) (by decide) (by decide) (by decide),wr 131121 (by decide) (by decide) (by decide) (by decide)]
    exact zero
  have wt : w.registers 131144=2*nu p*p.radius:=(wr 131144 (by decide) (by decide) (by decide) (by decide)).trans weight
  have bu : w.indices 131112=a.indices 130805:=(wi 131112 (by decide)).trans lptr
  have bv : w.indices 131113=a.indices 130806:=gv.trans (same 130806 (by decide))
  have wu : atReal p.n (w.indices 131112) w=atReal p.n (a.indices 130805) a:=by funext j;change w.memory (w.indices 131112+j.val)=_;rw [wm,bu];rfl
  have wv : atReal p.n (w.indices 131113) w=atReal p.n (a.indices 130806) a:=by funext j;change w.memory (w.indices 131113+j.val)=_;rw [wm,bv];rfl
  obtain ⟨u,last,ec,hc,cc,ml,acc,il,rl⟩:=computed_coefficient p E w rfl ((wi 131100 (by decide)).trans order) _ _
    ((wi 131110 (by decide)).trans ptr) ((wi 131119 (by decide)).trans len) ((wi 131111 (by decide)).trans first)
    (by rw [wi 131114 (by decide),wi 131100 (by decide)];exact stride) wz wt
  have base' : baseValue w=coefficient p A (realDirection (atReal p.n (a.indices 130805) a) (atReal p.n (a.indices 130806) a)):=by
    change baseValue g=_
    simpa only [transU,transV] using base
  rw [wu,wv,wm,base'] at acc
  have err:=paper_base_coefficient p E A _ _ hu hv ere eim
  have sub:=execute_sequence baseDot publishedHistory s g last v u eb hb ec
  have full:=execute_sequence initialHistory (sequenceProgram baseDot publishedHistory) a mid _ 23 _ ei hi sub
  have stop:=halted_sequence initialHistory (sequenceProgram baseDot publishedHistory) _ (halted_sequence baseDot publishedHistory last hc)
  refine ⟨_,_,full,stop,by omega,ml.trans wm,?_,?_,?_⟩
  · have eq : nominalDirection p.n a=realDirection (atReal p.n (a.indices 130805) a) (atReal p.n (a.indices 130806) a):=by
      ext i j;simp [nominalDirection,Gather.rankDirection,nominalLeft,nominalRight,inputTerm,atReal,realDirection,rowOuter,outerProduct]
    rw [eq];exact acc.le.trans err
  · intro i h;exact (il i (by omega)).trans ((wi i (by omega)).trans (same i h))
  · intro i h;exact (rl i (by omega) (by omega) (by omega)).trans
      ((wr i (by omega) (by omega) (by omega) (by omega)).trans (ri i (by omega)))

end NLARootBatch.Proxy
end
