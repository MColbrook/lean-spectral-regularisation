module

public import SpectralRegularisation.Implementation.RootGeneralAuxiliaryProductArgsWork

@[expose] public section

/-! Row-major physical layout for the three products. Each square output
gets its own live interval. The identity builder also gets its additional
square of scratch. The successive FFT calls may reuse everything above
their individually specified scratch start. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralAuxiliaryLayout
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootGeneralAuxiliaryProduct

structure Layout where
  n : ℕ
  r : ℕ
  lambda : ℕ
  query : ℕ
  qptr : ℕ
  gen : ℕ
  front : ℕ

def Layout.right (g : Layout) := g.front+2*g.n
def Layout.ones (g : Layout) := g.right+2*g.n
def Layout.negative (g : Layout) := g.ones+2*g.n
def Layout.identity (g : Layout) := g.negative+2*g.n*g.r
def Layout.spare (g : Layout) := g.identity+2*g.n*g.n
def Layout.cauchy (g : Layout) := g.spare+2*g.n*g.n
def Layout.coordinates (g : Layout) := g.cauchy+2*g.n*g.n
def Layout.auxiliary (g : Layout) := g.coordinates+2*g.n*g.n
def Layout.endPtr (g : Layout) := g.auxiliary+2*g.n*g.n

def memoryLayout (s : MachineState) : Layout :=
  ⟨s.indices 0,s.indices 1,s.indices 113703,s.indices 113707,s.indices 113704,
    s.indices 125022,s.indices 31⟩

structure Book (g : Layout) (s : MachineState) : Prop where
  order : bank s 0=g.n
  rank : bank s 1=g.r
  lambda : bank s 2=g.lambda
  query : bank s 3=g.query
  qptr : bank s 4=g.qptr
  gen : bank s 5=g.gen
  front : bank s 6=g.front
  one : bank s 7=1
  two : bank s 8=2
  vector : bank s 9=2*g.n
  rectangle : bank s 10=2*g.n*g.r
  square : bank s 11=2*g.n*g.n
  right : bank s 13=g.right
  ones : bank s 14=g.ones
  negative : bank s 15=g.negative
  identity : bank s 16=g.identity
  spare : bank s 17=g.spare
  cauchy : bank s 18=g.cauchy
  coordinates : bank s 19=g.coordinates
  auxiliary : bank s 20=g.auxiliary
  endPtr : bank s 21=g.endPtr

theorem Book.transfer {g : Layout} {s f : MachineState} (h : Book g s)
    (same : ∀ i, 128000 ≤ i → f.indices i=s.indices i) : Book g f := by
  have eqb (i : ℕ) : bank f i=bank s i := same _ (by omega)
  exact ⟨(eqb 0).trans h.order,
    (eqb 1).trans h.rank,
    (eqb 2).trans h.lambda,
    (eqb 3).trans h.query,
    (eqb 4).trans h.qptr,
    (eqb 5).trans h.gen,
    (eqb 6).trans h.front,
    (eqb 7).trans h.one,
    (eqb 8).trans h.two,
    (eqb 9).trans h.vector,
    (eqb 10).trans h.rectangle,
    (eqb 11).trans h.square,
    (eqb 13).trans h.right,
    (eqb 14).trans h.ones,
    (eqb 15).trans h.negative,
    (eqb 16).trans h.identity,
    (eqb 17).trans h.spare,
    (eqb 18).trans h.cauchy,
    (eqb 19).trans h.coordinates,
    (eqb 20).trans h.auxiliary,
    (eqb 21).trans h.endPtr⟩

def upperPorts : Ports := ⟨0,7,0,3,13,14,14,16,18,19⟩
def middlePorts : Ports := ⟨0,1,0,2,3,15,5,18,19,20⟩
def lowerPorts : Ports := ⟨0,7,0,6,2,14,14,19,20,21⟩

theorem upper_args {g : Layout} {s : MachineState} (h : Book g s) :
    Args g.n 1 g.n g.query g.right g.ones g.ones g.identity g.cauchy g.coordinates (run (argCode upperPorts) s) := by
  simpa only [upperPorts,h.order,h.one,h.query,h.right,h.ones,h.identity,h.cauchy,h.coordinates] using arg_values upperPorts s

theorem middle_args {g : Layout} {s : MachineState} (h : Book g s) :
    Args g.n g.r g.n g.lambda g.query g.negative g.gen g.cauchy g.coordinates g.auxiliary (run (argCode middlePorts) s) := by
  simpa only [middlePorts,h.order,h.rank,h.lambda,h.query,h.negative,h.gen,h.cauchy,h.coordinates,h.auxiliary] using arg_values middlePorts s

theorem lower_args {g : Layout} {s : MachineState} (h : Book g s) :
    Args g.n 1 g.n g.front g.lambda g.ones g.ones g.coordinates g.auxiliary g.endPtr (run (argCode lowerPorts) s) := by
  simpa only [lowerPorts,h.order,h.one,h.front,h.lambda,h.ones,h.coordinates,h.auxiliary,h.endPtr] using arg_values lowerPorts s

structure Live (g : Layout) : Prop where
  lambda : g.lambda+2*g.n ≤ g.front
  query : g.query+2*g.n ≤ g.front
  qptr : g.qptr+2*g.n*g.r ≤ g.front
  gen : g.gen+2*g.r*g.n ≤ g.front

theorem product_spans {g : Layout} (h : Live g) :
    NLACauchyDenseDomain.SourcesBefore g.n 1 g.n g.query g.right g.ones g.ones g.identity g.cauchy g.coordinates ∧
    NLACauchyDenseDomain.SourcesBefore g.n g.r g.n g.lambda g.query g.negative g.gen g.cauchy g.coordinates g.auxiliary ∧
    NLACauchyDenseDomain.SourcesBefore g.n 1 g.n g.front g.lambda g.ones g.ones g.coordinates g.auxiliary g.endPtr := by
  rcases h with ⟨hl,hz,hq,hg⟩
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_,?_⟩⟩ <;>
    simp only [Layout.endPtr,Layout.auxiliary,Layout.coordinates,Layout.cauchy,Layout.spare,
      Layout.identity,Layout.negative,Layout.ones,Layout.right,Nat.mul_one,Nat.one_mul] <;> omega

end NLARootGeneralAuxiliaryLayout
end
