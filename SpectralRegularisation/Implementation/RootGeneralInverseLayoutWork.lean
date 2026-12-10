module

public import SpectralRegularisation.Implementation.RootGeneralAuxiliaryLayoutWork
public import SpectralRegularisation.Implementation.RootGeneralAuxiliaryCallWork

@[expose] public section

/-! Workspace for recovering Y⁻¹ = U (L Y U)⁻¹ L after the structured
inverse. The ordinary transposes leave one additional row between the
source and destination, as required by the strided gather kernel. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralInverse
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootGeneralAuxiliaryProduct
  NLARootGeneralAuxiliaryLayout

def negOnesAddr (front : ℕ) := front
def ukAddr (n front : ℕ) := front+2*n
def firstTransposeAddr (n front : ℕ) := ukAddr n front+2*n*n+2*n
def leftProductAddr (n front : ℕ) := firstTransposeAddr n front+2*n*n
def coordinateInverseAddr (n front : ℕ) := leftProductAddr n front+2*n*n+2*n
def recoveryEnd (n front : ℕ) := coordinateInverseAddr n front+2*n*n

def recoveryCode : List Assignment := [
  .add 128039 128031 128009,.add 128038 128039 128011,.add 128040 128038 128009,
  .add 128041 128040 128011,.add 128037 128041 128011,.add 128042 128037 128009,
  .add 128043 128042 128011]

structure RecoveryBook (g : Layout) (baseAddr : ℕ) (s : MachineState) : Prop extends Book g s where
  anchor : bank s 31=baseAddr
  uk : bank s 39=ukAddr g.n baseAddr
  firstTranspose : bank s 40=firstTransposeAddr g.n baseAddr
  leftProduct : bank s 41=leftProductAddr g.n baseAddr
  coordinateInverse : bank s 42=coordinateInverseAddr g.n baseAddr
  finish : bank s 43=recoveryEnd g.n baseAddr

theorem recovery_frame (s : MachineState) (i : ℕ) (hi : i < 128037 ∨ 128044 ≤ i) :
    (run recoveryCode s).indices i=s.indices i := by
  apply run_index_outside
  intro e he
  have bounds : ∀ a ∈ recoveryCode, 128037 ≤ destination a ∧ destination a < 128044 := by decide
  have := bounds e he
  omega

theorem recover_addresses {g : Layout} (s : MachineState) (h : Book g s) (front : ℕ) (ha : bank s 31=front) :
    RecoveryBook g front (run recoveryCode s) := by
  let t:=run recoveryCode s
  have cp (i : ℕ) (hi : i < 37) : bank t i=bank s i:=recovery_frame s _ (Or.inl (by omega))
  have b : Book g t :=
    ⟨(cp 0 (by decide)).trans h.order,
     (cp 1 (by decide)).trans h.rank,
     (cp 2 (by decide)).trans h.lambda,
     (cp 3 (by decide)).trans h.query,
     (cp 4 (by decide)).trans h.qptr,
     (cp 5 (by decide)).trans h.gen,
     (cp 6 (by decide)).trans h.front,
     (cp 7 (by decide)).trans h.one,
     (cp 8 (by decide)).trans h.two,
     (cp 9 (by decide)).trans h.vector,
     (cp 10 (by decide)).trans h.rectangle,
     (cp 11 (by decide)).trans h.square,
     (cp 13 (by decide)).trans h.right,
     (cp 14 (by decide)).trans h.ones,
     (cp 15 (by decide)).trans h.negative,
     (cp 16 (by decide)).trans h.identity,
     (cp 17 (by decide)).trans h.spare,
     (cp 18 (by decide)).trans h.cauchy,
     (cp 19 (by decide)).trans h.coordinates,
     (cp 20 (by decide)).trans h.auxiliary,
     (cp 21 (by decide)).trans h.endPtr⟩
  have eqs:=NLANaturalIndexSSA.run_equations recoveryCode (by decide) s
  have adds (d i j : ℕ) (hm : Assignment.add (128000+d) (128000+i) (128000+j) ∈ recoveryCode) :
      bank t d=bank t i+bank t j:=eqs _ hm
  have a31: bank t 31=front := (cp 31 (by decide)).trans ha
  have a39 : bank t 39=ukAddr g.n front := (adds 39 31 9 (by decide)).trans (congrArg₂ (·+·) a31 b.vector)
  have a38 : bank t 38=ukAddr g.n front+2*g.n*g.n := (adds 38 39 11 (by decide)).trans (congrArg₂ (·+·) a39 b.square)
  have a40 : bank t 40=firstTransposeAddr g.n front := (adds 40 38 9 (by decide)).trans (congrArg₂ (·+·) a38 b.vector)
  have a41 : bank t 41=leftProductAddr g.n front := (adds 41 40 11 (by decide)).trans (congrArg₂ (·+·) a40 b.square)
  have a37 : bank t 37=leftProductAddr g.n front+2*g.n*g.n := (adds 37 41 11 (by decide)).trans (congrArg₂ (·+·) a41 b.square)
  have a42 : bank t 42=coordinateInverseAddr g.n front := (adds 42 37 9 (by decide)).trans (congrArg₂ (·+·) a37 b.vector)
  have a43 : bank t 43=recoveryEnd g.n front := (adds 43 42 11 (by decide)).trans (congrArg₂ (·+·) a42 b.square)
  exact ⟨b,a31,a39,a40,a41,a42,a43⟩

theorem RecoveryBook.transfer {g : Layout} {a : ℕ} {s f : MachineState} (h : RecoveryBook g a s)
    (same : ∀ i, 128000 ≤ i → f.indices i=s.indices i) : RecoveryBook g a f := by
  have eqb (i : ℕ) : bank f i=bank s i:=same _ (by omega)
  exact ⟨h.toBook.transfer same,(eqb 31).trans h.anchor,(eqb 39).trans h.uk,
    (eqb 40).trans h.firstTranspose,(eqb 41).trans h.leftProduct,(eqb 42).trans h.coordinateInverse,(eqb 43).trans h.finish⟩

def upperInversePorts : Ports := ⟨0,7,0,3,13,14,14,20,39,40⟩
def transposedLeftPorts : Ports := ⟨0,7,0,2,6,31,14,40,41,42⟩

end NLARootGeneralInverse
end
