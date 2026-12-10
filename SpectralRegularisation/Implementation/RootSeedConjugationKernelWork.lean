module

public import SpectralRegularisation.Implementation.RootSeedInitializedExecutionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedConjugationMachine
open DeterministicSpectralRegularisation

theorem square_product_kernel (n K L B : ℕ)
    (hKB : K+2*n*n ≤ B) (hLB : L+2*n*n ≤ B)
    (s : MachineState) (hpc : s.pc=0)
    (hN : s.indices 47000=n) (hCols : s.indices 47001=n)
    (hK : s.indices 47002=K) (hL : s.indices 47003=L) (hB : s.indices 47004=B) :
    ∃f, execute NLAOrdinaryRectangularProductProgram.matrixProgram
        (NLAOrdinaryRectangularProductProgram.clock n n) s=some f ∧
      Halted NLAOrdinaryRectangularProductProgram.matrixProgram f ∧
      NLARootSeedKrylovWordBridge.matrixWords n B f.memory=
        NLARootSeedKrylovWordBridge.matrixWords n K s.memory*
          NLARootSeedKrylovWordBridge.matrixWords n L s.memory ∧
      NLARootSeedKrylovMachine.SpanFrame s f B (n*n) ∧
      NLARootSeedKrylovMachine.KernelFrame s f :=by
  obtain ⟨f,he,hh,hpcf,h0,h1,h15,h16,h17,hw,hm,hi,hr⟩:=
    NLAOrdinaryRectangularProductRoot.matrixProgram_correct n n K L B s hpc
      hN hCols hK hL hB hKB hLB
  refine ⟨f,he,hh,?_,?_,?_⟩
  · ext row col
    change NLAPolynomialDegree.readComplex f.memory B (row.val*n+col.val)=
      ∑i : Fin n, NLAPolynomialDegree.readComplex s.memory K (row.val*n+i.val)*
        NLAPolynomialDegree.readComplex s.memory L (i.val*n+col.val)
    exact (hw row.val row.isLt col.val col.isLt).trans
      (Finset.sum_range (fun i => NLAPolynomialDegree.readComplex s.memory K (row.val*n+i)*
        NLAPolynomialDegree.readComplex s.memory L (i*n+col.val)))
  · simpa [NLARootSeedKrylovMachine.SpanFrame,Nat.mul_assoc] using hm
  · exact ⟨fun i h => hi i (by omega),fun r h => hr r (by omega)⟩

end NLARootSeedConjugationMachine
end
