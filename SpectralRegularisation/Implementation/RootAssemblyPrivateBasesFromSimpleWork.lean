module

public import SpectralRegularisation.Implementation.RootAssemblyPrivateComputedBasesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000
namespace NLARootAssemblyGridOrigin
open Matrix DeterministicSpectralRegularisation NLARootAssemblyBasisFile NLARootAssemblyBasisWrite NLARootAssemblyPaddedBasis
  NLAMatrixMemoryRefinement NLARootAssemblyRetainedCoordinates NLARootLiteralFirstSelection NLABalancedRecoveryStageSequence
  NLARootAssemblyFirstStop NLARootAssemblyShiftWrite NLARootAssemblyPrivateDescent NLARootAssemblyPrivateArena NLARootAssemblyPrivateReturn

/-- The existing initialized basis solve uses distinct output eigenvalues to
justify its divisions. The earlier general interface also supplied error and
condition bounds; those are proved separately for frozen-score parents. -/
theorem solve_initialized_of_simple {n m base:ℕ} (hm:m≤n) (hn:0<n) (A:CMatrix n) (sel par s:MachineState)
    (e:Fin m ↪ Fin n) (o:Output (n-m)) (z:ℂ) (M:File n)
    (data:Function.Injective (assembledOutput hm A sel par e o z).eigenvalues)
    (setup:Layout n base s)
    (value:contents n base s=initialized (cut hm) par o (assembledOutput hm A sel par e o z).eigenvalues M)
    (next:s.indices 150137=s.indices 150136+2*(n*n)) (room:s.indices 150137+2*(n*n)≤base)
    (gy:∀ x j,M 21 x (cut hm (.inl j))=(readMatrix par.memory (par.indices 91064) n*matrix n sel 120002) x (e j))
    (gz:∀ x j,M 23 x (cut hm (.inl j))=(matrix n sel 120003*readMatrix par.memory (par.indices 91063) n) (e j) x):
    let out:=assembledOutput hm A sel par e o z
    ∃ t f,execute calculateAndStore t {s with pc:=0}=some f ∧ Halted calculateAndStore f ∧
      t≤700*(n+1)^3+390 ∧ readMatrix f.memory (s.indices 150136) n=out.eigenbasis ∧
      readMatrix f.memory (s.indices 150137) n=out.inverseEigenbasis ∧
      (∀ j,j<s.indices 150136 → f.memory j=s.memory j) ∧
      (∀ i,60600≤ i → f.indices i=s.indices i) ∧ (∀ i,210≤ i → f.registers i=s.registers i):=by
  intro out
  let q:=cut hm
  let R:=fun i=>readMatrix par.memory (par.indices i) n
  let Y:=R 91064*matrix n sel 120002
  let Z:=matrix n sel 120003*R 91063
  let X:CMatrix m:=fun a j=>Y (q (.inl a)) (e j)
  let W:CMatrix m:=fun j a=>Z (e j) (q (.inl a))
  let v:=nodes n sel ∘ e
  let w:=fun j=>2*o.eigenvalues j+z
  let N:=initialized q par o out.eigenvalues M
  have actual:contents n base s=N:=value
  have vals:out.eigenvalues ∘ q=Sum.elim v w:=by
    funext j
    change Sum.elim v w (q.symm (q j))=_
    rw [q.symm_apply_apply]
  obtain ⟨rx,rw',eu,ev⟩:=initialized_blocks q e par o out.eigenvalues M Y Z gy gz
  obtain ⟨_,_,_,_,tval,sval,jval,diag,ones,eye⟩:=initialized_matrices q par o out.eigenvalues M
  have apart:Function.Injective out.eigenvalues:=data
  obtain ⟨t,f,ex,hf,budget,right,left,mem,idx,reg⟩:=stored_block_bases s setup hn out.eigenvalues apart
    (by rw [actual];exact diag) (by rw [actual];exact ones) (by rw [actual];exact eye) next room
    q X W o.eigenbasis o.inverseEigenbasis v w (by rw [actual];exact rx) (by rw [actual];exact rw')
      (by rw [actual];exact eu) (by rw [actual];exact ev) vals
  change N 4=R 91065 at tval
  change N 5=R 91063 at sval
  change N 6=R 91064 at jval
  rw [actual,sval,tval] at right
  rw [actual,jval,tval] at left
  exact ⟨_,_,ex,hf,budget,undo_cut _ _ _ right,undo_cut _ _ _ left,mem,idx,reg⟩


theorem solve_gathered_of_simple {n m base:ℕ} (hm:m≤n) (hn:0<n) (A:CMatrix n) (sel par s:MachineState)
    (e:Fin m ↪ Fin n) (o:Output (n-m)) (z:ℂ)
    (data:Function.Injective (assembledOutput hm A sel par e o z).eigenvalues)
    (setup:Layout n base s) (origin:InputMetadata base par s o (assembledOutput hm A sel par e o z).eigenvalues)
    (gy:∀ x j,contents n base s 21 x (cut hm (.inl j))=(readMatrix par.memory (par.indices 91064) n*matrix n sel 120002) x (e j))
    (gz:∀ x j,contents n base s 23 x (cut hm (.inl j))=(matrix n sel 120003*readMatrix par.memory (par.indices 91063) n) (e j) x):
    let out:=assembledOutput hm A sel par e o z
    ∃ t f,execute solveGathered t {s with pc:=0}=some f ∧ Halted solveGathered f ∧ t≤solveCost n m ∧
      readMatrix f.memory (s.indices 150136) n=out.eigenbasis ∧ readMatrix f.memory (s.indices 150137) n=out.inverseEigenbasis ∧
      (∀ j,j<s.indices 150136 → f.memory j=s.memory j) ∧
      (∀ i,60600≤ i → i<150144 ∨ 150149< i → f.indices i=s.indices i) ∧ (∀ i,210≤ i → f.registers i=s.registers i):=by
  intro out
  let q:=cut hm
  obtain ⟨t,g,ex,hg,ct,value,external,idx,reg⟩:=initialize_all s par o out.eigenvalues setup origin hn hm q (fun _=>rfl) (fun _=>rfl)
  have cfg:Layout n base g:=⟨(idx _ (by decide) (by decide)).trans setup.dimension,fun i=>(idx _
    (by dsimp [key];omega) (Or.inr (by dsimp [key];omega))).trans (setup.pointers i)⟩
  have gData:=metadata_after par s g origin idx external
  obtain ⟨u,f,ey,hf,cu,right,left,mem,id,re⟩:=solve_initialized_of_simple hm hn A sel par g e o z (contents n base s) data cfg value gData.pair gData.afterBases gy gz
  have full:=execute_sequence _ _ {s with pc:=0} g f _ _ ex hg ey
  have y:=idx 150136 (by decide) (by decide)
  have zptr:=idx 150137 (by decide) (by decide)
  have span:s.indices 150136≤base:=by have a:=origin.pair;have b:=origin.afterBases;omega
  refine ⟨_,_,full,halted_sequence _ _ _ hf,?_,?_,?_,?_,?_,?_⟩
  · dsimp [solveCost];omega
  · change readMatrix f.memory (s.indices 150136) n=_
    rwa [y] at right
  · change readMatrix f.memory (s.indices 150137) n=_
    rwa [zptr] at left
  · intro j low
    exact (mem _ (by rwa [y])).trans (external _ (Or.inl (low.trans_le span)))
  · intro i hi preserved
    exact (id _ hi).trans (idx _ hi preserved)
  · intro i hi;exact (re _ hi).trans (reg _ hi)


theorem gather_and_store_of_simple {n m:ℕ} (hm:m≤n) (hn:0<n) (A:CMatrix n) (sel par s:MachineState)
    (e:Fin m ↪ Fin n) (o:Output (n-m)) (z:ℂ) (mono:StrictMono e)
    (rng:∀ k,(∃ i,e i=k) ↔ scoreWord sel k≤(sel.registers 114001)^2)
    (data:Function.Injective (assembledOutput hm A sel par e o z).eigenvalues) (selection:BasisSelection n sel s) (origin:PhysicalOperands par s o)
    (pair:s.indices 150137=s.indices 150136+2*(n*n)) (room:2*n≤s.indices 150136)
    (values:∀ i:Fin n,NLAPolynomialDegree.readComplex s.memory (s.indices 150136-2*n) i.val=(assembledOutput hm A sel par e o z).eigenvalues i)
    (Y:readMatrix s.memory (s.indices 150136) n=readMatrix par.memory (par.indices 91064) n*matrix n sel 120002)
    (Z:readMatrix s.memory (s.indices 150137) n=matrix n sel 120003*readMatrix par.memory (par.indices 91063) n):
    let out:=assembledOutput hm A sel par e o z
    ∃ t f,execute gatherAndStore t {s with pc:=0}=some f ∧ Halted gatherAndStore f ∧ t≤gatherStoreCost n m ∧
      readMatrix f.memory (s.indices 150136) n=out.eigenbasis ∧ readMatrix f.memory (s.indices 150137) n=out.inverseEigenbasis ∧
      (∀ j,j<s.indices 150136 → f.memory j=s.memory j) ∧
      (∀ i,needed i ∨ i=150136 ∨ i=150137 → f.indices i=s.indices i) ∧ (∀ i,210≤ i → f.registers i=s.registers i):=by
  intro out
  let base:=fileBase n (s.indices 150136)
  let q:=cut hm
  obtain ⟨t,g,ex,hg,ct,cfg,count,cols,rows,frame,idx,reg⟩:=gather_both sel s selection hn e mono rng pair
  have keep:=gather_operand_indices s g t ex
  have y:=keep 150136 (Or.inr (Or.inl rfl))
  have zg:=keep 150137 (Or.inr (Or.inr rfl))
  have big:s.indices 150137+2*(n*n)≤base:=by dsimp only [base,fileBase];rw [pair];omega
  have before:s.indices 150136≤slot base n 21:=by
    have low:base≤slot base n 21:=by simp [slot]
    omega
  have external:∀ j,j<s.indices 150136 → g.memory j=s.memory j:=fun j hj=>frame j (Or.inl (hj.trans_le before))
  have input:InputMetadata base par g o out.eigenvalues:=by
    refine ⟨transport_operands par s g o origin keep external,?_,?_,?_,?_⟩
    · rwa [zg]
    · rwa [zg,y]
    · rwa [y]
    · intro i
      rw [y,←values i]
      have hi:=i.isLt
      apply congrArg₂ Complex.mk <;> apply external <;> omega
  have col (i:Fin n) (j:Fin m):contents n base g 21 i (q (.inl j))=(readMatrix par.memory (par.indices 91064) n*matrix n sel 120002) i (e j):=by
    have h:j.val<n:=by have hj:=j.isLt;omega
    exact (cols j i h).trans (congrFun (congrFun Y i) (e j))
  have row (i:Fin n) (j:Fin m):contents n base g 23 i (q (.inl j))=(matrix n sel 120003*readMatrix par.memory (par.indices 91063) n) (e j) i:=by
    have h:j.val<n:=by have hj:=j.isLt;omega
    exact (rows j i h).trans (congrFun (congrFun Z (e j)) i)
  obtain ⟨u,f,ey,hf,cu,right,left,mem,id,re⟩:=solve_gathered_of_simple hm hn A sel par g e o z data cfg input col row
  have full:=execute_sequence _ _ {s with pc:=0} g f _ _ ex hg ey
  refine ⟨_,_,full,halted_sequence _ _ _ hf,?_,?_,?_,?_,?_,?_⟩
  · dsimp [gatherStoreCost];omega
  · change readMatrix f.memory (s.indices 150136) n=_;rwa [y] at right
  · change readMatrix f.memory (s.indices 150137) n=_;rwa [zg] at left
  · intro j low;exact (mem _ (by rwa [y])).trans (external _ low)
  · intro i hi
    have h:60600≤ i ∧ (i<150144 ∨ 150149< i):=by rcases hi with (rfl|rfl|rfl|rfl|rfl|rfl)|rfl|rfl <;> decide
    exact (id _ h.1 h.2).trans (keep i hi)
  · intro i hi;exact (re i hi).trans (reg i (by omega))


theorem protected_gather_and_store_of_simple {n m:ℕ} (hm:m≤n) (hn:0<n) (A:CMatrix n) (sel par s:MachineState)
    (e:Fin m ↪ Fin n) (o:Output (n-m)) (z:ℂ) (mono:StrictMono e)
    (rng:∀ k,(∃ i,e i=k) ↔ scoreWord sel k≤(sel.registers 114001)^2)
    (data:Function.Injective (assembledOutput hm A sel par e o z).eigenvalues) (selection:BasisSelection n sel s) (origin:PhysicalOperands par s o)
    (pair:s.indices 150137=s.indices 150136+2*(n*n)) (room:2*n≤s.indices 150136)
    (values:∀ i:Fin n,NLAPolynomialDegree.readComplex s.memory (s.indices 150136-2*n) i.val=(assembledOutput hm A sel par e o z).eigenvalues i)
    (Y:readMatrix s.memory (s.indices 150136) n=readMatrix par.memory (par.indices 91064) n*matrix n sel 120002)
    (Z:readMatrix s.memory (s.indices 150137) n=matrix n sel 120003*readMatrix par.memory (par.indices 91063) n):
    let out:=assembledOutput hm A sel par e o z
    ∃ t f,execute (protectShift gatherAndStore) t {s with pc:=0}=some f ∧ Halted (protectShift gatherAndStore) f ∧ t≤gatherStoreCost n m+6 ∧
      readMatrix f.memory (s.indices 150136) n=out.eigenbasis ∧ readMatrix f.memory (s.indices 150137) n=out.inverseEigenbasis ∧
      (∀ j,j<s.indices 150136 → f.memory j=s.memory j) ∧
      (∀ i,needed i ∨ i=150136 ∨ i=150137 → f.indices i=s.indices i) ∧ f.registers 8=s.registers 8 ∧ f.registers 13=s.registers 13:=by
  intro out
  have original:PhysicalOperands par (NLARootAssemblyBasisWrite.saved s) o:=⟨origin.dimension,origin.childOrder,origin.parentRead,origin.parentRoom,origin.childRead,origin.childRoom⟩
  have select:BasisSelection n sel (NLARootAssemblyBasisWrite.saved s):=⟨selection.dimension,by simpa [NLARootAssemblyBasisWrite.saved] using selection.cutoff,selection.scores,selection.room⟩
  obtain ⟨t,f,ex,hf,ct,right,left,mem,idx,reg⟩:=gather_and_store_of_simple hm hn A sel par (NLARootAssemblyBasisWrite.saved s) e o z mono rng data select original pair room values Y Z
  obtain ⟨g,eg,hg,gm,gi,re,im⟩:=protect_shift gatherAndStore s f t ex hf (reg 150300 (by decide)) (reg 150301 (by decide))
  refine ⟨_,_,eg,hg,by omega,?_,?_,?_,?_,re,im⟩
  · rw [gm];exact right
  · rw [gm];exact left
  · intro j low;rw [gm];exact mem _ low
  · intro i hi;rw [gi];exact idx _ hi


theorem compute_private_bases_of_simple {n m:ℕ} (hm:m≤n) (hn:0<n) (a:ℕ) (A:CMatrix n)
    (sel par old last:MachineState) (e:Fin m ↪ Fin n) (mono:StrictMono e)
    (rng:∀ k,(∃ i,e i=k) ↔ scoreWord sel k≤(sel.registers 114001)^2)
    (access:Access n m par (viewpoint a old)) (tr:NeededTransport a old last)
    (cursor:(viewpoint a old).indices 31=(viewpoint a old).indices 150100+words (n-m))
    (selection:BasisSelection n sel (viewpoint a last))
    (yp:(viewpoint a last).indices 150136=basisBase n (n-m) ((viewpoint a old).indices 150100))
    (zp:(viewpoint a last).indices 150137=basisBase n (n-m) ((viewpoint a old).indices 150100)+2*(n*n))
    (ym:basisProductAt n a 150136 last=readMatrix par.memory (par.indices 91064) n*matrix n sel 120002)
    (zm:basisProductAt n a 150137 last=matrix n sel 120003*readMatrix par.memory (par.indices 91063) n)
    (z:ℂ) (measured:Function.Injective (assembledOutput hm A sel par e (response 0 a (n-m) old) z).eigenvalues)
    (ev:∀ i:Fin n,readComplex (viewpoint a last).memory
      (NLARootAssemblySpectrumWrite.base n (n-m) ((viewpoint a old).indices 150100)) i.val=
      (assembledOutput hm A sel par e (response 0 a (n-m) old) z).eigenvalues i):
    let addr:=NLARootAssemblySpectrumWrite.base n (n-m) ((viewpoint a old).indices 150100)
    let o:=assembledOutput hm A sel par e (response 0 a (n-m) old) z
    ∃ k solved,execute (instructions 0 0 (protectShift gatherAndStore)) (3*k) {last with pc:=0}=some solved ∧
      Halted (instructions 0 0 (protectShift gatherAndStore)) solved ∧ k≤3200*(n+1)^3+1406 ∧
      NeededTransport a old solved ∧ solved.registers (bank 0 8)=last.registers (bank 0 8) ∧
      solved.registers (bank 0 13)=last.registers (bank 0 13) ∧
      (∀ i:Fin n,readComplex (viewpoint a solved).memory addr i.val=o.eigenvalues i) ∧
      readMatrix (viewpoint a solved).memory (addr+2*n) n=o.eigenbasis ∧
      readMatrix (viewpoint a solved).memory (addr+2*n+2*(n*n)) n=o.inverseEigenbasis:=by
  intro addr o
  let s:=viewpoint a last
  let d:=n-m
  have y:s.indices 150136=addr+2*n:=yp
  have zz:s.indices 150137=addr+2*n+2*(n*n):=zp
  have step:s.indices 150137=s.indices 150136+2*(n*n):=by rw [y,zz]
  have source:=physical_operands a par old last access tr cursor yp
  have listed (i:Fin n):NLAPolynomialDegree.readComplex s.memory (s.indices 150136-2*n) i.val=o.eigenvalues i:=by
    rw [y,Nat.add_sub_cancel]
    exact ev i
  obtain ⟨k,out,eo,ho,ck,right,left,mem,idx,re,im⟩:=protected_gather_and_store_of_simple hm hn A sel par s e _ z mono rng measured selection source step (by rw [y];omega) listed ym zm
  obtain ⟨solved,ey,hy,sim,_⟩:=run_private 0 a (protectShift gatherAndStore) {s with pc:=0} {last with pc:=0} out k
    (viewpoint_sim a last tr.offset tr.stride) eo ho
  have same:(viewpoint a solved).memory=out.memory:=by
    funext j
    change solved.memory (a+4*j)=_
    simpa only [Fin.val_zero,Nat.add_zero] using sim.memory j
  have before:(viewpoint a old).indices 31≤s.indices 150136:=by
    rw [y,cursor]
    change (viewpoint a old).indices 150100+words d≤(viewpoint a old).indices 150100+words d+4*(n*n)+2*n
    exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have transport:NeededTransport a old solved:=by
    refine ⟨by simpa using sim.offset,sim.stride,?_,?_⟩
    · intro i hi ne;exact (sim.idx i).trans ((idx i (Or.inl hi)).trans (tr.indices i hi ne))
    · intro j low
      rw [same]
      exact (mem _ (low.trans_le before)).trans (tr.memory j low)
  have kc:=gather_store_clock hm
  refine ⟨_,_,ey,hy,by omega,transport,(sim.regs 8).trans re,(sim.regs 13).trans im,?_,?_,?_⟩
  · intro i
    rw [same]
    have low (j:ℕ) (hj:j<2*n):out.memory (addr+j)=s.memory (addr+j):=mem _ (by rw [y];omega)
    have hi:=i.isLt
    have rr:=low (2*i.val) (by omega)
    have ii:=low (2*i.val+1) (by omega)
    have wordsEq:readComplex out.memory addr i.val=readComplex s.memory addr i.val:=
      congrArg₂ Complex.mk rr (by simpa only [Nat.add_assoc] using ii)
    exact wordsEq.trans (ev i)
  · rw [same,←y];exact right
  · rw [same,←zz];exact left

end NLARootAssemblyGridOrigin
end
