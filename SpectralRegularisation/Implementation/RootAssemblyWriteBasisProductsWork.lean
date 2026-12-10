module


public import SpectralRegularisation.Implementation.RootAssemblyBasisMatrixFrameWork
public import SpectralRegularisation.Implementation.RootAssemblyBasisMatrixLayoutWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyBasisWrite
open DeterministicSpectralRegularisation Matrix NLANaturalIndexCode NLABalancedRecoveryStageSequence NLAMatrixMemoryRefinement NLARootSeedOrdinaryMatrixProduct NLAOrdinaryRectangularProductProgram

def firstBasis:=sequenceProgram (program basisArgs) (product 91064 120002 150136)
def bothBases:=sequenceProgram firstBasis (product 120003 91063 150137)

theorem write_bases (s:MachineState)
    (room:∀ i:ℕ,i=91063 ∨ i=91064 ∨ i=120002 ∨ i=120003 →
      s.indices i+2*(s.indices 150082*s.indices 150082)≤basisBase (s.indices 150082) (s.indices 114013) (s.indices 150100)) :
    let n:=s.indices 150082
    let a:=basisBase n (s.indices 114013) (s.indices 150100)
    let b:=a+2*(n*n)
    ∃ (t:ℕ) (f:MachineState),execute bothBases t {s with pc:=0}=some f ∧ Halted bothBases f ∧ t≤100*(n+1)^3+32 ∧
      f.indices 150136=a ∧ f.indices 150137=b ∧
      readMatrix f.memory a n=readMatrix s.memory (s.indices 91064) n*readMatrix s.memory (s.indices 120002) n ∧
      readMatrix f.memory b n=readMatrix s.memory (s.indices 120003) n*readMatrix s.memory (s.indices 91063) n ∧
      (∀ j,j<a ∨ b+2*(n*n)≤j → f.memory j=s.memory j) ∧
      (∀ j,47200≤j → j<150130 ∨ 150137 < j → f.indices j=s.indices j) ∧ (∀ j,8≤j → f.registers j=s.registers j):=by
  intro n a b
  let g:=run basisArgs {s with pc:=0}
  obtain ⟨ya,zb,idx⟩:=basis_args s
  have cfg:=program_correct basisArgs {s with pc:=0} rfl
  have gm:g.memory=s.memory:=run_memory _ _
  have gn:g.indices 150082=n:=idx _ (by decide)
  have gs:g.indices 91063=s.indices 91063:=idx _ (by decide)
  have gj:g.indices 91064=s.indices 91064:=idx _ (by decide)
  have gx:g.indices 120002=s.indices 120002:=idx _ (by decide)
  have gw:g.indices 120003=s.indices 120003:=idx _ (by decide)
  obtain ⟨x,ex,hx,matY,frX,ix,rx⟩:=square_real_frame 91064 120002 150136 g (by decide) (by decide) (by decide)
    (by rw [gj,gn,ya];exact room _ (Or.inr (Or.inl rfl))) (by rw [gx,gn,ya];exact room _ (Or.inr (Or.inr (Or.inl rfl))))
  let v:=relocateState (program basisArgs).length x
  have left:=execute_sequence (program basisArgs) _ {s with pc:=0} g x _ _ cfg.1 cfg.2.1 ex
  have leftH:Halted firstBasis v:=halted_sequence _ _ _ hx
  have vn:v.indices 150082=n:=(ix _ (by decide)).trans gn
  have vb:v.indices 150137=b:=(ix _ (by decide)).trans zb
  have vw:v.indices 120003=s.indices 120003:=(ix _ (by decide)).trans gw
  have vs:v.indices 91063=s.indices 91063:=(ix _ (by decide)).trans gs
  have ab:a≤b:=Nat.le_add_right _ _
  obtain ⟨y,ey,hy,matZ,frY,iy,ry⟩:=square_real_frame 120003 91063 150137 v (by decide) (by decide) (by decide)
    (by rw [vw,vn,vb];exact (room _ (Or.inr (Or.inr (Or.inr rfl)))).trans ab)
    (by rw [vs,vn,vb];exact (room _ (Or.inl rfl)).trans ab)
  have full:=execute_sequence firstBasis _ {s with pc:=0} v y _ _ left leftH ey
  have fx (j:ℕ) (region:j<a ∨ b≤j):x.memory j=s.memory j:=by
    exact (frX _ (by rw [ya,gn];exact region)).trans (congrFun gm j)
  have fy (j:ℕ) (region:j<b ∨ b+2*(n*n)≤j):y.memory j=v.memory j:=by
    exact frY _ (by rw [vb,vn];exact region)
  refine ⟨_,_,full,halted_sequence _ _ _ hy,?_,(iy _ (by decide)).trans ((ix _ (by decide)).trans ya),(iy _ (by decide)).trans vb,?_,?_,?_,?_,?_⟩
  · have len:basisArgs.length=15:=rfl
    change basisArgs.length+1+(7+clock (g.indices 150082) (g.indices 150082))+1+(7+clock (v.indices 150082) (v.indices 150082))≤_
    rw [len,gn,vn];have cost:=squareClock_le n;omega
  · change readMatrix y.memory a n=_
    rw [NLARootSeedTriangularViews.readMatrix_prefix_eq n a b _ x.memory le_rfl (fun j hj=>fy _ (Or.inl hj))]
    change readMatrix x.memory (g.indices 150136) (g.indices 150082)=readMatrix g.memory (g.indices 91064) (g.indices 150082)*readMatrix g.memory (g.indices 120002) (g.indices 150082) at matY
    rw [show g.indices 150136=a from ya,gn,gj,gx,gm] at matY
    exact matY
  · change readMatrix y.memory b n=_
    rw [vb,vn,vw,vs] at matZ
    have low (i:ℕ) (safe:s.indices i+2*(n*n)≤a):readMatrix v.memory (s.indices i) n=readMatrix s.memory (s.indices i) n:=
      NLARootSeedTriangularViews.readMatrix_prefix_eq n _ a _ _ safe (fun j hj=>fx _ (Or.inl hj))
    rw [matZ,low _ (room _ (Or.inr (Or.inr (Or.inr rfl)))),low _ (room _ (Or.inl rfl))]
  · intro j region
    exact (fy j (by omega)).trans (fx j (by omega))
  · intro j high outside
    exact (iy _ high).trans ((ix _ high).trans (idx _ outside))
  · intro j high
    exact (ry _ high).trans ((rx _ high).trans (congrFun (run_reals basisArgs {s with pc:=0}) j))

end NLARootAssemblyBasisWrite
end
