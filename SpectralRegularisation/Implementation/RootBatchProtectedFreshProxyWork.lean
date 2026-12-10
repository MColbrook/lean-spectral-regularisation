module

public import SpectralRegularisation.Implementation.RootBatchSignSetupOnIntegerGramsWork
public import SpectralRegularisation.Implementation.RootBatchPhysicalProxyFreshWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
namespace NLARootBatch.Proxy
open DeterministicSpectralRegularisation NLARootBatch.Packed NLARootBatch.LaneGuard NLARootLocalStagePotential NLARootIndividualReference
def proxySetupSaves:=signSetupSaves++[114003,114352,120002,120003,120004,178110,178111,178240,178241,179060,179061,180000,180012,180013,183040,183041]
def proxyAfterSigns:=protect prepareActualProxy proxySetupSaves
theorem prepared_proxy_saves (p:Parameters) (a:MachineState) (pc:a.pc=0) (small:frob (physicalE p.n a)≤p.delta)
    (n:a.indices 130800=p.n) (L:a.indices 91010=p.L) (d:a.registers 90000=p.delta)
    (live:a.indices 118000+2*(p.n*p.n)≤a.indices 31):
    ∃t f M,execute proxyAfterSigns t a=some f ∧ Halted proxyAfterSigns f ∧ t≤5500*p.n^2*p.L+7*proxySetupSaves.length ∧
      StoredPenaltyPlanes p.n (fieldBits p) (penaltyHeight p:ℤ) M f ∧ f.registers 131163=penaltyMesh p ∧
      (∀s,∀i<p.n,∀j<p.n,-(penaltyHeight p:ℤ)≤M s i j ∧ M s i j≤(penaltyHeight p:ℤ)) ∧
      (∀s,∀i j:Fin p.n,|penaltyMesh p*(M s i.val j.val:ℝ)-part s (physicalE p.n a i j)|≤penaltyMesh p) ∧
      f.indices 31=proxyBook p.n (proxyBook p.n (a.indices 31)) ∧ (∀x,x<a.indices 31 → f.memory x=a.memory x) ∧
      (∀s:Bool,a.indices 31≤f.indices (colSlot s) ∧ a.indices 31≤f.indices (biasSlot s)) ∧
      ∀k,k∈proxySetupSaves → f.indices k=a.indices k ∧ f.registers k=a.registers k:=by
  obtain ⟨u,b,M,go,stop,clock,planes,mesh,range,approx,top,old,_,place⟩:=prepare_original_proxy_fresh p a pc small n L d live
  have reset:({a with pc:=0}:MachineState)=a:=by cases a;simpa using pc.symm
  have cap (i:ℕ)(hi:i∈proxySetupSaves):i<220000:=by
    simp only [proxySetupSaves,signSetupSaves,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hi;omega
  obtain ⟨f,ex,hf,mem,ix,re⟩:=protect_many (s:=a) (by rwa [reset]) stop proxySetupSaves cap
  rw [reset] at ex
  have keep(i:ℕ)(hi:i∈proxySetupSaves):f.indices i=a.indices i ∧ f.registers i=a.registers i:=by
    simp only [ix i (cap _ hi),re i (cap _ hi),if_pos hi,true_and]
  have ni(i:ℕ)(lo:i<220000)(hi:i∉proxySetupSaves):f.indices i=b.indices i:=by rw [ix i lo,if_neg hi]
  have nr(i:ℕ)(lo:i<220000)(hi:i∉proxySetupSaves):f.registers i=b.registers i:=by rw [re i lo,if_neg hi]
  have c(s:Bool):f.indices (colSlot s)=b.indices (colSlot s):=ni _ (by cases s <;> decide) (by cases s <;> decide)
  have bb(s:Bool):f.indices (biasSlot s)=b.indices (biasSlot s):=ni _ (by cases s <;> decide) (by cases s <;> decide)
  have fr:=ni 31 (by decide) (by decide)
  refine ⟨_,_,M,ex,hf,by omega,⟨(keep _ (by decide)).1.trans n,(ni _ (by decide) (by decide)).trans planes.kb,
    (nr _ (by decide) (by decide)).trans planes.bias,(nr _ (by decide) (by decide)).trans planes.radix,
    (nr _ (by decide) (by decide)).trans planes.width,?_,?_,?_⟩,(nr _ (by decide) (by decide)).trans mesh,range,approx,
    fr.trans top,fun x hx=>(congrFun mem x).trans (old x hx),?_,keep⟩
  · intro side;rw [c,bb,mem];exact planes.tables side
  · intro side;rw [c,fr];exact planes.cols side
  · intro side;rw [bb,fr];exact planes.biases side
  · intro side;rw [c,bb];exact place side
end NLARootBatch.Proxy
end
