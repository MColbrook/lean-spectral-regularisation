module

public import SpectralRegularisation.Implementation.RootFinalStoredLayoutWork
public import SpectralRegularisation.Implementation.RealWordSubtractWork

@[expose] public section

/-! The diagonal writer, two matrix products, and the subtraction each
expose their actual result and preserve the lower live memory. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFinalStoredOutput
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLARootFinalAssemblyArguments
  NLARootFinalAssemblyBackendStages NLAMatrixMemoryRefinement NLARootFinalAssemblyViews

def Lower (limit : ℕ) (s f : MachineState) : Prop := ∀ x, x < limit → f.memory x=s.memory x

structure Step (p : Program) (cost : ℝ) (limit : ℕ) (s f : MachineState) (t : ℕ) : Prop where
  run : execute p t s=some f
  halt : Halted p f
  clock : (t : ℝ) ≤ cost
  mem : Lower limit s f
  idx : ∀ i, 50000 ≤ i → f.indices i=s.indices i

def diagProgram : Program := configuredProgram (copyArguments 50000 50004 50012) NLARootDiagonalMatrix.diagonalProgram

theorem diag_call {g : Layout} (s : MachineState) (pc : s.pc=0) (b : Book g s) (live : Live g) :
    ∃ t f,Step diagProgram (4+(1000*(g.n+1)^2 : ℕ)) g.diag s f t ∧
      readMatrix f.memory g.diag g.n=diagonal (fun i : Fin g.n=>readComplex s.memory g.z i.val) := by
  let xs:=copyArguments 50000 50004 50012
  let a:=entryState xs s
  have args:=copy_arguments_values 50000 50004 50012 (by decide) (by decide) (by decide) s b.zero
  obtain ⟨u,e,ex,hh,ct,h⟩:=NLARootDiagonalMatrix.diagonalProgram_correct g.n g.z g.diag a rfl
    (args.1.trans b.order) (args.2.1.trans b.z) (args.2.2.trans b.diag)
    (Or.inl (by have hz:=live.z;dsimp [Layout.diag,Layout.wHigh,Layout.xHigh,Layout.zHigh,Layout.vector] at *;omega))
  let f:=relocateState (program xs).length e
  have out : readMatrix e.memory g.diag g.n=diagonal (fun i : Fin g.n=>readComplex s.memory g.z i.val) := by
    have he : (fun i j : Fin g.n=>NLAPolynomialDegree.readComplex e.memory g.diag (i.val*g.n+j.val))=
        diagonal (fun i : Fin g.n=>NLAPolynomialDegree.readComplex a.memory g.z i.val):=h.matrix
    rw [show a.memory=s.memory from entry_memory xs s] at he
    apply Matrix.ext
    intro i j
    have value:=congrFun (congrFun he i) j
    simpa only [readMatrix,NLAMatrixBlockGather.complexWord,NLAPolynomialDegree.readComplex,
      DeterministicSpectralRegularisation.readComplex,Nat.mul_comm] using value
  refine ⟨xs.length+1+u,f,⟨configured_execute _ _ _ _ _ pc ex,configured_halted _ _ _ hh,?_,?_,?_⟩,out⟩
  · have l : xs.length=3:=rfl
    rw [l];exact_mod_cast (show 3+1+u ≤ 4+1000*(g.n+1)^2 by omega)
  · intro x hx
    exact (h.outside x (Or.inl hx)).trans (congrFun (entry_memory xs s) x)
  · intro i hi
    exact (h.indices i (by omega)).trans (argument_high_frame xs (copy_arguments_destinations _ _ _) s i hi)

def squareProgram (p : Program) (lr rr out : ℕ) := configuredProgram (matrixArguments lr rr out) p

theorem square_call {g : Layout} {q R : ℕ} {C : ℝ} {p : Program}
    (spec : NLAExternalUniformMatrixBackend.StandaloneSpec p q R 3 C)
    (s : MachineState) (pc : s.pc=0) (b : Book g s) (lr rr out : ℕ)
    (il : 50000 ≤ lr) (ir : 50000 ≤ rr) (io : 50000 ≤ out) :
    ∃ t f,Step (squareProgram p lr rr out) (5+C*((max 1 g.n:ℕ):ℝ)^(3:ℝ)) (s.indices out) s f t ∧
      readMatrix f.memory (s.indices out) g.n=readMatrix s.memory (s.indices lr) g.n*readMatrix s.memory (s.indices rr) g.n := by
  let xs:=matrixArguments lr rr out
  let target:=s.indices out
  have args:=matrix_arguments_values lr rr out il ir io s b.zero
  have lim : target ≤ NLAMatrixRootSetup.rawEnd g.n (s.indices lr) (s.indices rr) target := by
    dsimp [NLAMatrixRootSetup.rawEnd];omega
  obtain ⟨t,f,run,halt,ct,mat,mem,idx⟩:=product_with_arguments p q R C spec xs g.n
    (s.indices lr) (s.indices rr) target target s pc ⟨args.1.trans b.order,args.2⟩
    (matrix_arguments_destinations _ _ _) lim
  exact ⟨t,f,⟨run,halt,by norm_num [show xs.length=4 from rfl] at ct ⊢;exact ct,fun x hx=>mem x hx (Or.inl hx),idx⟩,mat⟩

def subArgs : List Assignment := [.add 0 50006 50050,.add 15 50014 50050,.add 16 50001 50050,.add 17 50005 50050]
def subProgram := configuredProgram subArgs NLARealWordSubtract.subtractProgram

theorem sub_call {g : Layout} (s : MachineState) (pc : s.pc=0) (b : Book g s) (live : Live g) :
    ∃ t f, Step subProgram (5+(9*g.square+7 : ℕ)) g.front s f t ∧
      readMatrix f.memory g.front g.n=readMatrix s.memory g.reconstruction g.n-readMatrix s.memory g.a g.n := by
  let a:=entryState subArgs s
  have args : a.indices 0=g.square ∧ a.indices 15=g.reconstruction ∧ a.indices 16=g.a ∧ a.indices 17=g.front := by
    simp [a,entryState,subArgs,run,applyAssignment,destination,value,b.square,b.reconstruction,b.a,b.front,b.zero]
  obtain ⟨u,e,ex,hh,_,ct,words,mem,_,ix,_⟩:=NLARealWordSubtract.subtractProgram_correct g.square
    g.reconstruction g.a g.front a rfl args.1 args.2.1 args.2.2.1 args.2.2.2
    (Or.inl (by dsimp [Layout.reconstruction,Layout.xd,Layout.diag,Layout.wHigh,Layout.xHigh,Layout.zHigh];omega))
    (Or.inr live.a)
  have rr:=readMatrix_of_subtracted_words g.n g.reconstruction g.a g.front a.memory e.memory words
  rw [show a.memory=s.memory from entry_memory _ _] at rr
  refine ⟨subArgs.length+1+u,_,⟨configured_execute _ _ _ _ _ pc ex,configured_halted _ _ _ hh,?_,?_,?_⟩,rr⟩
  · change ((4+1+u : ℕ) : ℝ) ≤ _
    exact_mod_cast (show 4+1+u ≤ 5+(9*g.square+7) by omega)
  · intro x hx
    exact (mem x (Or.inl hx)).trans (congrFun (entry_memory subArgs s) x)
  · intro i hi
    exact (ix i (by omega)).trans (argument_high_frame subArgs (by simp [subArgs,destination]) s i hi)

end NLARootFinalStoredOutput
end
