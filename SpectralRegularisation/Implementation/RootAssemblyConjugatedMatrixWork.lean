module


public import SpectralRegularisation.Implementation.RootAssemblyConjugateArgsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootAssemblyShiftWrite
open DeterministicSpectralRegularisation Matrix NLANaturalIndexCode NLABalancedRecoveryStageSequence
 NLAMatrixMemoryRefinement NLARootSeedOrdinaryMatrixProduct NLAOrdinaryRectangularProductProgram NLARootAssemblyPrivateReturn

/-- Two ordinary square products conjugate the stored parent matrix by its
previously stored basis and inverse. Both scratch outputs follow the intact child
packet. The visible output is the second product. -/
theorem conjugate_run (s:MachineState) (n:ℕ) (nn:s.indices 150082=n)
    (room:∀ i:ℕ,i=91063 ∨ i=91064 ∨ i=91065 → s.indices i+2*(n*n)≤s.indices 150100) :
    let a:=s.indices 150100+words (s.indices 114013)
    let b:=a+2*(n*n)
    ∃ t f,execute conjugate t {s with pc:=0}=some f ∧ Halted conjugate f ∧
      t≤100*(n+1)^3+24 ∧ f.indices 150122=b ∧
      readMatrix f.memory b n=readMatrix s.memory (s.indices 91063) n*readMatrix s.memory (s.indices 91065) n*
        readMatrix s.memory (s.indices 91064) n ∧
      (∀ j,j<a ∨ b+2*(n*n)≤j → f.memory j=s.memory j) ∧ (∀ j,150126≤j → f.indices j=s.indices j) := by
  intro a b
  let g:=run leftArgs {s with pc:=0}
  obtain ⟨de,ne,ls,ts,os,sa,sb,zero,n0,ip⟩:=left_words s
  simp only [nn] at de ne sb n0
  have lg:=program_correct leftArgs {s with pc:=0} rfl
  have gm:g.memory=s.memory:=run_memory leftArgs {s with pc:=0}
  have before (i:ℕ) (h:i=91063 ∨ i=91064 ∨ i=91065):s.indices i+2*(n*n)≤a:=(room i h).trans (Nat.le_add_right _ _)
  obtain ⟨x,ep,hp,_,_,_,_,mat,fr,keep,_⟩:=squareProgram_correct n (s.indices 91063) (s.indices 91065) a {g with pc:=0}
    rfl de ne ls ts os (before _ (Or.inl rfl)) (before _ (Or.inr (Or.inr rfl)))
  let v:=relocateState (program leftArgs).length x
  have ew:=execute_sequence (program leftArgs) matrixProgram {s with pc:=0} g x _ _ lg.1 lg.2.1 ep
  have wh:Halted leftProduct v:=halted_sequence _ _ _ hp
  have high (i:ℕ) (hi:47200≤ i):v.indices i=g.indices i:=keep i hi
  let h:=run rightArgs {v with pc:=0}
  have hm:h.memory=x.memory:=run_memory rightArgs {v with pc:=0}
  have hg:=program_correct rightArgs {v with pc:=0} rfl
  obtain ⟨dd,ee,l,r,o⟩:=right_words v ((high 150120 (by decide)).trans zero)
  have vn:v.indices 150082=n:=(high 150082 (by decide)).trans n0
  have va:v.indices 150121=a:=(high 150121 (by decide)).trans sa
  have vb:v.indices 150122=b:=(high 150122 (by decide)).trans sb
  have vr:v.indices 91064=s.indices 91064:=(high 91064 (by decide)).trans ip
  obtain ⟨y,ey,hy,_,_,_,_,ans,fr2,keep2,_⟩:=squareProgram_correct n a (s.indices 91064) b {h with pc:=0} rfl
    (dd.trans vn) (ee.trans vn) (l.trans va) (r.trans vr) (o.trans vb) le_rfl
    ((before _ (Or.inr (Or.inl rfl))).trans (Nat.le_add_right _ _))
  have er:=execute_sequence (program rightArgs) matrixProgram {v with pc:=0} h y _ _ hg.1 hg.2.1 ey
  let last:=relocateState (program rightArgs).length y
  have halt:Halted rightProduct last:=halted_sequence _ _ _ hy
  have both:=execute_sequence leftProduct rightProduct {s with pc:=0} v last _ _ ew wh er
  have below:readMatrix x.memory (s.indices 91064) n=readMatrix s.memory (s.indices 91064) n:=by
    apply NLARootSeedTriangularViews.readMatrix_prefix_eq n _ a _ _ (before _ (Or.inr (Or.inl rfl)))
    intro j hj
    exact (fr j (Or.inl hj)).trans (congrFun gm j)
  refine ⟨_,_,both,halted_sequence _ _ _ halt,?_,?_,?_,?_,?_⟩
  · have lc:leftArgs.length=16:=rfl
    have rc:rightArgs.length=5:=rfl
    have cc:=squareClock_le n
    omega
  · change y.indices 150122=b
    rw [keep2 _ (by decide)]
    change h.indices 150122=b
    simpa [h,rightArgs,run,applyAssignment,destination,value] using vb
  · change readMatrix y.memory b n=_
    change readMatrix y.memory b n=readMatrix h.memory a n*readMatrix h.memory (s.indices 91064) n at ans
    change readMatrix x.memory a n=readMatrix g.memory (s.indices 91063) n*readMatrix g.memory (s.indices 91065) n at mat
    rwa [hm,below,mat,gm] at ans
  · intro j range
    change y.memory j=s.memory j
    have lo:a≤b:=Nat.le_add_right _ _
    have far2:j<b ∨ b+2*(n*n)≤j:=by omega
    have far:j<a ∨ a+2*(n*n)≤j:=by dsimp [b] at range;omega
    exact (fr2 j far2).trans ((congrFun hm j).trans ((fr j far).trans (congrFun gm j)))
  · intro j hj
    change y.indices j=s.indices j
    have hi:47200≤j:=by omega
    have ho:h.indices j=v.indices j:=by
      apply run_index_outside; simp [rightArgs,destination];omega
    have go:g.indices j=s.indices j:=by
      apply run_index_outside; simp [leftArgs,destination];omega
    exact (keep2 j hi).trans (ho.trans ((high j hi).trans go))

end NLARootAssemblyShiftWrite
end
