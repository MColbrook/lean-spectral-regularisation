module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetAxisIdentityWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLANaturalIndexCode
def localAxisCode(side column:Bool):=IndexTest.code 191401 193225 (decodedTaylorAxis column) (program (singletonAxisArgs side column))
def localAxisKept (side column:Bool)(j:ℕ):Prop:=decodedAxisKept column j ∧ j∉(singletonAxisArgs side column).map destination
instance(side column:Bool)(j:ℕ):Decidable (localAxisKept side column j):=inferInstanceAs (Decidable (_∧_))
theorem AxisEquivalent.refl(a:Axis):AxisEquivalent a a:=⟨rfl,rfl,rfl,rfl,fun _=>rfl⟩
theorem read_local_axis {k T G:ℕ}(side column:Bool)(x:Fin k→ℂ)(z:ℂ)(key:ℕ→GridKey)(expected:ℕ→Axis)
    (a:MachineState)(pc:a.pc=0)(size:a.indices 193173=k)(total:a.indices 193225=G)(bound:a.indices 191401≤G)
    (within:∀ j,j<G → j/1681≤T)
    (book:∀ j,j<G → StoredCandidate x z T (j/1681) (key j) (a.indices 191400+4*j) a.memory)
    (model:∀ j,j<G → ∃ l u bit,LocatedRange x (j/1681) (key j) l u ∧
      (bit=1 ↔ key j∈acceptedKeys x z T (j/1681)) ∧ (bit=0 ∨ bit=1) ∧
      expected j=taylorAxis (j/1681) k (a.indices 193174) (a.indices 193175) j l bit)
    (last:expected G=singletonAxis G (a.indices 193175) (a.indices 190565)
      (a.indices (if side then 192135 else 192132)) (a.indices 190566) (a.indices 190302)):
    ∃ t f,execute (localAxisCode side column) t a=some f ∧ Halted (localAxisCode side column) f ∧
      t≤3*T+47+11*Nat.clog 2 (k+1) ∧ AxisEquivalent (axisAt column f) (expected (a.indices 191401)) ∧
      f.memory=a.memory ∧ (∀ j,localAxisKept side column j → f.indices j=a.indices j) ∧
      ∀ j,4≤j → j∉[191407,190440,190441,191408] → f.registers j=a.registers j:=by
  let c:MachineState:={a with pc:=0}
  by_cases hit:a.indices 191401<G
  · have chosen:=book _ hit
    obtain ⟨t,f,l,u,bit,ex,hf,cost,realRange,on,binary,_,returned,mem,fi,fr⟩:=
      decoded_taylor_axis column x z (key (a.indices 191401)) c rfl rfl size chosen
    obtain ⟨go,halt⟩:=IndexTest.take_true 191401 193225 (decodedTaylorAxis column) (program (singletonAxisArgs side column)) a f t pc (by omega) ex hf
    obtain ⟨l',u',bit',range',on',binary',e⟩:=model _ hit
    have lev:=within _ hit
    refine ⟨_,_,go,halt,?_,?_,mem,fun j ok=>fi j ok.1,fr⟩
    · change 1+t≤_; change t≤3*(a.indices 191401/1681)+46+11*Nat.clog 2 (k+1) at cost;omega
    · change AxisEquivalent (axisAt column f) _
      rw [returned,e];exact taylor_axes_same realRange range' on on' binary binary'
  · have pos:a.indices 191401=G:=by omega
    obtain ⟨f,ex,hf,axis,mem,reg,idx⟩:=singleton_axis side column c rfl
    obtain ⟨go,halt⟩:=IndexTest.take_false 191401 193225 (decodedTaylorAxis column) (program (singletonAxisArgs side column)) a f 7 pc (by omega) ex hf
    refine ⟨_,_,go,halt,by omega,?_,mem,fun j ok=>idx j ok.2,fun j _ _=>congrFun reg j⟩
    change AxisEquivalent (axisAt column f) _
    rw [pos,last,axis,show c.indices 193225=G from total]
    exact AxisEquivalent.refl _
end NLARootBatch.LocalTarget
end
