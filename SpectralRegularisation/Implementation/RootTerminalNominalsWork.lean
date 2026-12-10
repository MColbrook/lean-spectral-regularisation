module

public import SpectralRegularisation.Implementation.RootTerminalSelectedVectorWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootTerminalNominal
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler NLABalancedRecoveryStageSequence
  NLAMatrixMemoryRefinement NLAIndividualMatrixVector NLARootTerminalDirection
open scoped Matrix.Norms.L2Operator

theorem row_at (memory : ℕ→ℝ) (n base : ℕ) (i j : Fin n) :
    NLAPolynomialDegree.readComplex memory (base+2*(n*i.val)) (j.val*1)=readMatrix memory base n i j := by
  rw [NLARootSeedDualRowsMeaning.readMatrix_entry]
  apply Complex.ext <;> dsimp [NLAPolynomialDegree.readComplex] <;> congr 1 <;> ring

theorem col_at (memory : ℕ→ℝ) (n base : ℕ) (i j : Fin n) :
    NLAPolynomialDegree.readComplex memory (base+2*i.val) (j.val*n)=readMatrix memory base n j i := by
  rw [NLARootSeedDualRowsMeaning.readMatrix_entry]
  apply Complex.ext <;> dsimp [NLAPolynomialDegree.readComplex] <;> congr 1 <;> ring

def pairProgram := sequenceProgram (selectedVector true) (selectedVector false)

theorem pair_correct (n : ℕ) (hn : 1≤n) (i : Fin n) (X W front : ℕ) (cw cx : ℝ)
    (s : MachineState) (pc : s.pc=0) (hn0 : s.indices 129020=n) (j0 : s.indices 129021=i.val)
    (x0 : s.indices 129022=X) (w0 : s.indices 129023=W) (f0 : s.indices 129024=front)
    (rw0 : s.registers 129031=cw) (rx0 : s.registers 129032=cx)
    (xspan : X+2*(n*n)≤front) (wspan : W+2*(n*n)≤front) (pw : 0<cw) (px : 0<cx) :
    ∃ t f,execute pairProgram t s=some f ∧ Halted pairProgram f ∧ t≤166*n+147 ∧
      (∀ k,k<front → f.memory k=s.memory k) ∧
      (∀ k,129020≤k → f.indices k=s.indices k) ∧ (∀ k,129020≤k → f.registers k=s.registers k) ∧
      readVector n f.memory (front+4*n)=nominal ((readMatrix s.memory W n) i) cw ∧
      readVector n f.memory (front+8*n)=nominal (fun j=>readMatrix s.memory X n j i) cx := by
  obtain ⟨u,a,e1,h1,c1,wa,ma,ia,ra⟩:=selected_vector true s pc (hn0 ▸ hn)
    (by rw [j0,hn0];exact i.isLt) (by simpa [baseSlot,w0,hn0,f0] using wspan)
    (by simpa [choice,rw0] using pw)
  let v:={a with pc:=0}
  have hn1 : v.indices 129020=n:=(ia _ (by decide)).trans hn0
  have j1 : v.indices 129021=i.val:=(ia _ (by decide)).trans j0
  have x1 : v.indices 129022=X:=(ia _ (by decide)).trans x0
  have f1 : v.indices 129024=front:=(ia _ (by decide)).trans f0
  have rx1 : v.registers 129032=cx:=(ra _ (by decide)).trans rx0
  obtain ⟨t,b,e2,h2,c2,wb,mb,ib,rb⟩:=selected_vector false v rfl (hn1 ▸ hn)
    (by rw [j1,hn1];exact i.isLt) (by simpa [baseSlot,x1,hn1,f1] using xspan)
    (by simpa [choice,rx1] using px)
  simp only [baseSlot,offset,stride,tmpOffset,outOffset,choice,ite_true,w0,f0,j0,hn0,rw0] at wa ma c1
  simp only [baseSlot,offset,stride,tmpOffset,outOffset,choice,Bool.false_eq_true,ite_false,
    x1,f1,j1,hn1,rx1] at wb mb c2
  have pa (k : ℕ) (hk : k<front) : a.memory k=s.memory k:=ma k (Or.inl (by omega)) (Or.inl (by omega))
  have pb (k : ℕ) (hk : k<front+6*n) : b.memory k=a.memory k:=mb k (Or.inl hk) (Or.inl (by omega))
  have eqX : readMatrix v.memory X n=readMatrix s.memory X n := by
    apply NLAIndividualAllocatedDirectionsState.matrix_prefix n _ _ _ _ xspan
    exact pa
  refine ⟨u+1+t,_,execute_sequence _ _ _ _ _ _ _ e1 h1 e2,halted_sequence _ _ _ h2,
    by omega,fun k hk=>(pb k (by omega)).trans (pa k hk),fun k hk=>(ib k hk).trans (ia k hk),
    fun k hk=>(rb k hk).trans (ra k hk),?_,?_⟩
  · funext j
    change NLAPolynomialDegree.readComplex b.memory (front+4*n) j.val=_
    have first : NLAPolynomialDegree.readComplex b.memory (front+4*n) j.val=
        NLAPolynomialDegree.readComplex a.memory (front+4*n) j.val := by
      apply Complex.ext
      · exact pb _ (by have:=j.isLt;omega)
      · exact pb _ (by have:=j.isLt;omega)
    rw [first,wa j j.isLt,row_at]
    rfl
  · funext j
    change NLAPolynomialDegree.readComplex b.memory (front+8*n) j.val=_
    rw [wb j j.isLt,col_at,eqX]
    rfl
end NLARootTerminalNominal
end
