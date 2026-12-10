module

public import SpectralRegularisation.Implementation.RootAssemblyFinalMatrixAndFieldsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace NLARootAssemblyGridOrigin
open NLARootAssemblyChildReceiver Matrix DeterministicSpectralRegularisation NLARootAssemblyPrivateDescent NLARootAssemblyPrivateArena NLARootAssemblyPrivateReturn
  NLARootAssemblyPublicError NLAMatrixMemoryRefinement NLARootAssemblyShiftWrite NLABalancedRecoveryStageSequence
  NLARootAssemblyPhysicalChild NLARootAssemblyRetainedCoordinates

/-- The reconstruction proof only requires the stored lower-left zero block.
This version is shared by frozen-mask and ordinary stopped parents. -/
theorem restored_matrix_of_triangular {n m base : ℕ} (hm:m≤n) (A:CMatrix n) (sel parent old shifted final:MachineState)
    (zero:∀ i j:Fin n,m ≤ i.val → j.val<m → readMatrix parent.memory (parent.indices 91065) n i j=0) (wr:WrittenBlock n m base parent old shifted final)
    (e:Fin m ↪ Fin n) :
    let S:=readMatrix parent.memory (parent.indices 91063) n
    let J:=readMatrix parent.memory (parent.indices 91064) n
    let F:=readMatrix (viewpoint base final).memory (parent.indices 91065) n
    let z:ℂ:=⟨shifted.registers (bank 0 8),shifted.registers (bank 0 13)⟩
    S*F*J-A=(assembledOutput hm A sel parent e (response 0 base (n-m) old) z).perturbation := by
  intro S J F z
  let T:=readMatrix parent.memory (parent.indices 91065) n
  let q:=cut hm
  let rot:=fun M:CMatrix n=>M.submatrix q q
  let H':=newBlock n m parent (response 0 base (n-m) old) z
  obtain ⟨upper,lower⟩:=wr
  have blocks:rot F=fromBlocks (rot T).toBlocks₁₁ (rot T).toBlocks₁₂ 0 H':=by
    ext a b
    cases a with
    | inl i =>
      cases b with
      | inl j => exact upper _ _ (Or.inl i.isLt)
      | inr j => exact upper _ _ (Or.inl i.isLt)
    | inr i =>
      cases b with
      | inl j =>
        change F (q (.inr i)) (q (.inl j))=0
        rw [show F (q (.inr i)) (q (.inl j))=T (q (.inr i)) (q (.inl j)) from upper _ _ (Or.inr j.isLt)]
        exact zero _ _ (cut_lower hm i) j.isLt
      | inr j => exact congrFun (congrFun lower i) j
  have mul (M N:CMatrix n):rot M*rot N=rot (M*N):=Matrix.submatrix_mul_equiv M N q q q
  change _=(rot S*fromBlocks (rot T).toBlocks₁₁ (rot T).toBlocks₁₂ 0 H'*rot J).submatrix q.symm q.symm-A
  rw [←blocks,mul,mul]
  congr 1
  ext i j
  simp [rot,Matrix.submatrix]


theorem store_inputs_frame_of_triangular {n m base:ℕ} (hm:m≤n) (A:CMatrix n) (sel parent old shifted written:MachineState)
    (zero:∀ i j:Fin n,m ≤ i.val → j.val<m → readMatrix parent.memory (parent.indices 91065) n i j=0) (wr:WrittenBlock n m base parent old shifted written)
    (ins:MatrixInputs n base parent written) :
    ∃ t f,execute (instructions 0 0 conjugate) (3*t) {written with pc:=0}=some f ∧ Halted (instructions 0 0 conjugate) f ∧
      t≤100*(n+1)^3+24 ∧
      (viewpoint base f).indices 150122=(viewpoint base written).indices 150100+words ((viewpoint base written).indices 114013)+2*(n*n) ∧
      (∀ j,(viewpoint base f).indices 150122+2*(n*n)≤j → (viewpoint base f).memory j=(viewpoint base written).memory j) ∧
      ∀ e:Fin m ↪ Fin n,let z:ℂ:=⟨shifted.registers (bank 0 8),shifted.registers (bank 0 13)⟩
        storedParent n base f-A=(assembledOutput hm A sel parent e (response 0 base (n-m) old) z).perturbation := by
  let s:=viewpoint base written
  obtain ⟨t,out,ex,halt,ct,addr,mat,frame,_⟩:=conjugate_run s n ins.size ins.room
  obtain ⟨f,ef,hf,sim,_⟩:=run_private 0 base conjugate s {written with pc:=0} out t
    (viewpoint_sim base written ins.offset ins.stride) ex halt
  have mem:(viewpoint base f).memory=out.memory:=by
    funext j
    change f.memory (base+4*j)=_
    simpa only [Fin.val_zero,Nat.add_zero] using sim.memory j
  have ptr:(viewpoint base f).indices 150122=out.indices 150122:=sim.idx 150122
  have actual:storedParent n base f=readMatrix parent.memory (parent.indices 91063) n*
      readMatrix s.memory (parent.indices 91065) n*readMatrix parent.memory (parent.indices 91064) n:=by
    unfold storedParent
    rw [mem,ptr,addr,mat]
    change readMatrix (viewpoint base written).memory ((viewpoint base written).indices 91063) n*
      readMatrix (viewpoint base written).memory ((viewpoint base written).indices 91065) n*
      readMatrix (viewpoint base written).memory ((viewpoint base written).indices 91064) n=_
    rw [ins.matrixAddr 91063 (Or.inl rfl),ins.matrixAddr 91065 (Or.inr (Or.inr rfl)),ins.matrixAddr 91064 (Or.inr (Or.inl rfl)),
      ins.basis 91063 (Or.inl rfl),ins.basis 91064 (Or.inr rfl)]
  refine ⟨t,f,ef,hf,ct,ptr.trans addr,?_,?_⟩
  · intro j hj
    rw [ptr,addr] at hj
    exact (congrFun mem j).trans (frame j (Or.inr hj))
  intro e z
  rw [actual]
  exact restored_matrix_of_triangular hm A sel parent old shifted written zero wr e


theorem finish_parent_fields_of_triangular {n m:ℕ} (hm:m≤n) (a:ℕ) (A:CMatrix n) (sel parent old solved:MachineState)
    (e:Fin m ↪ Fin n) (z:ℂ) (zero:∀ i j:Fin n,m ≤ i.val → j.val<m → readMatrix parent.memory (parent.indices 91065) n i j=0)
    (order:parent.indices 91063+2*(n*n)≤parent.indices 91064 ∧ parent.indices 91064+2*(n*n)≤parent.indices 91065)
    (access:Access n m parent (viewpoint a old)) (tr:NeededTransport a old solved)
    (phase:(⟨solved.registers (bank 0 8),solved.registers (bank 0 13)⟩:ℂ)=z):
    let d:=n-m
    let addr:=NLARootAssemblySpectrumWrite.base n d ((viewpoint a old).indices 150100)
    let o:=assembledOutput hm A sel parent e (response 0 a d old) z
    (∀ i:Fin n,readComplex (viewpoint a solved).memory addr i.val=o.eigenvalues i) →
    readMatrix (viewpoint a solved).memory (addr+2*n) n=o.eigenbasis →
    readMatrix (viewpoint a solved).memory (addr+2*n+2*(n*n)) n=o.inverseEigenbasis →
    ∃ (ta tb:ℕ) (f:MachineState),execute finishParentMatrix (3*ta+1+3*tb) {solved with pc:=0}=some f ∧ Halted finishParentMatrix f ∧
      ta≤18*d*d+15*d+35 ∧ tb≤100*(n+1)^3+24 ∧
      storedParent n a f-A=o.perturbation ∧ storedValues n a f=o.eigenvalues ∧
      storedBasisAt (2*n) n a f=o.eigenbasis ∧ storedBasisAt (2*n+2*(n*n)) n a f=o.inverseEigenbasis:=by
  intro d addr o values right left
  obtain ⟨ta,g,ex,hg,ca,ins,firstSafe,ptr,dim,block⟩:=write_products_needed_frame n m a hm parent old solved order access tr
  obtain ⟨tb,f,ey,hf,cb,loc,lastSafe,stored⟩:=store_inputs_frame_of_triangular hm A sel parent old solved g zero block ins
  have full:=execute_sequence _ _ {solved with pc:=0} g f _ _ ex hg ey
  have atAddr:(viewpoint a f).indices 150122+2*(n*n)=addr:=by
    rw [loc,ptr,dim]
    change (viewpoint a old).indices 150100+words d+2*(n*n)+2*(n*n)=(viewpoint a old).indices 150100+words d+4*(n*n)
    omega
  have keep (j:ℕ) (hj:addr≤j):(viewpoint a f).memory j=(viewpoint a solved).memory j:=by
    have low:(viewpoint a old).indices 150100≤addr:=by dsimp only [addr,NLARootAssemblySpectrumWrite.base];omega
    exact (lastSafe j (by rwa [atAddr])).trans (firstSafe _ (low.trans hj))
  have read (p k:ℕ) (hp:addr≤p):readComplex (viewpoint a f).memory p k=readComplex (viewpoint a solved).memory p k:=
    congrArg₂ Complex.mk (keep _ (by omega)) (keep _ (by omega))
  have basis (off:ℕ) (B:CMatrix n) (known:readMatrix (viewpoint a solved).memory (addr+off) n=B):
      storedBasisAt off n a f=B:=by
    ext i j
    have entry:=congrFun (congrFun known i) j
    rw [NLARootSeedDualRowsMeaning.readMatrix_entry] at entry
    change readComplex (viewpoint a f).memory ((viewpoint a f).indices 150122+2*(n*n)+off) (i.val*n+j.val)=_
    rw [atAddr,read (addr+off) _ (by omega)]
    exact entry
  have mat:=stored e
  rw [phase] at mat
  refine ⟨_,_,_,full,halted_sequence _ _ _ hf,ca,cb,mat,?_,basis _ _ right,?_⟩
  · funext i
    change readComplex (viewpoint a f).memory ((viewpoint a f).indices 150122+2*(n*n)) i.val=_
    rw [atAddr,read addr _ (le_refl _)]
    exact values i
  · apply basis
    simpa only [Nat.add_assoc] using left

end NLARootAssemblyGridOrigin
end
