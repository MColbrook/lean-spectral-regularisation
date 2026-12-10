module

public import SpectralRegularisation.Implementation.RootBatchPencilSeedBankWork

@[expose] public section

/-! The certified old-pole stage supplies every numerical and memory
premise for the ordinary starter-record initialiser. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Log.Pack
open DeterministicSpectralRegularisation NLAMatrixMemoryRefinement NLAPolynomialDegree Matrix
  NLARootOldPoleSeedFacts NLARootOldPoleInitialRuntime NLARootOldPoleInitialSource
  NLARootOldPoleRuntimeMeaning NLARootOldPoleOneColumn NLAResolventTrueVectors NLARootBatch.Log
open scoped Matrix.Norms.L2Operator

theorem start_from_starter {n q R : ℕ} {initial final : MachineState}
    (A Xold Yold : CMatrix n) (f : SeedFacts n initial A Xold Yold)
    (hM : 1 ≤ initial.indices 107700) (hr : 0 < initial.registers 106180) (hrOne : initial.registers 106180≤1)
    (hNext : initial.registers 90000^2*(initial.indices 107700:ℝ)/
      ((2:ℝ)^40*(initial.indices 0:ℝ)^2*(initial.indices 91010:ℝ)) < (2*initial.registers 106180)^2)
    (h : NLARootOldPoleInitialRuntime.Result q R initial final) :
    ∃ (D : SourceData n 1 1) (t : ℕ) (g : MachineState),
      execute seedBankCode t {final with pc:=0}=some g ∧ Halted seedBankCode g ∧ t≤36*n+100 ∧
      g.indices 131200=n ∧ g.indices 131201=1 ∧ g.indices 131202=final.indices 31 ∧
      g.indices 130801=recordBase n (final.indices 31) 1 ∧ g.indices 130802=0 ∧ g.indices 31=g.indices 130801 ∧
      (∀ x,x<final.indices 31 → g.memory x=final.memory x) ∧
      D.B=D.X₀*(Matrix.diagonal D.eigenvals+coord (storedTerm n (final.indices 31) g.memory))*D.W₀ ∧
      D.B=readMatrix final.memory (final.indices 21) n ∧
      D.X₀=readMatrix final.memory (final.indices 19) n ∧
      D.W₀=readMatrix final.memory (final.indices 20) n ∧
      D.eigenvals=NLAIndividualMatrixVector.readVector n final.memory (final.indices 15) ∧
      D.H=paperH n initial ∧ ‖D.B-A‖ < initial.registers 90000/3 := by
  obtain ⟨D,db,dx,dw,nodes,q,v,coreVal,H,gr,gl,err,disc⟩:=
    NLARootBatch.starter_source_data A Xold Yold f hM hr hrOne hNext h
  have dimension:=f.dimension
  subst n
  let s:={final with pc:=0}
  have room : s.indices 17+2*(initial.indices 0)≤s.indices 31:=by
    change final.indices 17+2*(initial.indices 0)≤final.indices 31
    rw [h.right_flat_pointer,h.frontier]
    unfold arenaEnd
    omega
  have real (i : Fin (initial.indices 0)) :
      star (NLAIndividualMatrixVector.readVector (initial.indices 0) final.memory (final.indices 17) i)=
        NLAIndividualMatrixVector.readVector (initial.indices 0) final.memory (final.indices 17) i:=by
    change star (NLAPolynomialDegree.readComplex final.memory (final.indices 17) i.val)=_
    rw [show NLAIndividualMatrixVector.readVector (initial.indices 0) final.memory (final.indices 17) i=
        NLAPolynomialDegree.readComplex final.memory (final.indices 17) i.val from rfl, h.flat_words i]
    try simp
  obtain ⟨t,g,ex,hg,ct,dim,rank,book,pending,count,top,fr,word⟩:=
    seed_bank_execute D s rfl h.dimension room q v coreVal real
  refine ⟨D,t,g,ex,hg,ct,dim,rank,book,pending,count,top,fr,?_,db,dx,dw,nodes,H,err⟩
  rw [word];exact initial_coordinate D _ _

end NLARootBatch.Log.Pack
end
