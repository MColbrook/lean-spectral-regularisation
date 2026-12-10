module


public import SpectralRegularisation.Implementation.RootAssemblyBasisInitializedValuesWork

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace NLARootAssemblyGridOrigin
open Matrix DeterministicSpectralRegularisation NLARootAssemblyBasisFile NLARootAssemblyBasisWrite NLARootAssemblyPaddedBasis
  NLAMatrixMemoryRefinement NLARootAssemblyRetainedCoordinates NLARootLiteralFirstSelection

theorem undo_cut {m d n:ℕ} (q:Fin m ⊕ Fin d ≃ Fin n) (B:CMatrix n) (L:Matrix (Fin m ⊕ Fin d) (Fin m ⊕ Fin d) ℂ)
    (eq:B.submatrix q q=L):B=L.submatrix q.symm q.symm:=by
  ext i j
  have found:=congrFun (congrFun eq (q.symm i)) (q.symm j)
  simpa only [Matrix.submatrix_apply,Equiv.apply_symm_apply] using found

theorem solve_initialized {n m base:ℕ} (hm:m≤n) (hn:0<n) (A:CMatrix n) (sel par s:MachineState)
    (e:Fin m ↪ Fin n) (o:Output (n-m)) (z:ℂ) (δ:ℝ) (M:File n)
    (data:MeasuredOutput hm A δ sel par e o z)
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
  have apart:Function.Injective out.eigenvalues:=data.2.1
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

end NLARootAssemblyGridOrigin
end
