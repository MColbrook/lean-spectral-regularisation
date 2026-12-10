module

/- Attributed source port of BatchedGeneralQRemainderDataWork; original pinned source SHA256 9e9fcc89a03db1725b698a6d4110bb1e2330e5e46f132ee54672a1d42da2ec26. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedGeneralQQuotientExecutionWork

@[expose] public section

/-! Three scalar row-by-column products and ordinary word subtraction.
All live arrays precede one shared matrix scratch region. The conservative
scratch base is a sum of concrete coarse span ends, computed by finitely
many charged index operations; no gap is cleared or scanned. -/
noncomputable section
namespace NLAFFTClientBatchedGeneralQRemainderData
open NLAFFTClientBatchedGeneralQQuotientData

def count (L : Layout) : ℕ:=2*L.n-1
def quotientCount (L : Layout) : ℕ:=NLABatchedGeneralQOrderLift.quotientCount L.n
def modulusCount (L : Layout) : ℕ:=min (L.n+1) (count L)
def quotientEnd (L : Layout) (qbase : ℕ) : ℕ:=qbase+2*(L.rhs*quotientCount L)
def commonBase (L : Layout) (qbase : ℕ) : ℕ:=quotientEnd L qbase+2*(count L+L.n+2)
def paddedRight (L : Layout) (qbase : ℕ) : ℕ:=commonBase L qbase+2*count L+2*L.n
def paddedModulus (L : Layout) (qbase : ℕ) : ℕ:=paddedRight L qbase+2*(L.rhs*count L)+2*(L.n+1)
def paddedQuotient (L : Layout) (qbase : ℕ) : ℕ:=paddedModulus L qbase+2*count L+2*quotientCount L
def firstBase (L : Layout) (qbase : ℕ) : ℕ:=paddedQuotient L qbase+2*(L.rhs*count L)
def secondBase (L : Layout) (qbase : ℕ) : ℕ:=firstBase L qbase+2*(L.rhs*count L)
def resultBase (L : Layout) (qbase : ℕ) : ℕ:=secondBase L qbase+2*(L.rhs*count L)

def coarseEnd (rows inner N keep left right output : ℕ) : ℕ:=
  (left+2*(rows*(inner*N)+inner*N+N))+(right+2*(inner*N+2*N))+
    (output+2*(rows*keep+2*keep))

def arena (L : Layout) (qbase : ℕ) : ℕ:=
  resultBase L qbase+2*(L.rhs*count L)+
    coarseEnd 1 L.width L.n (count L) L.usource L.vsource (commonBase L qbase)+
    coarseEnd L.rhs 1 (count L) (count L) (paddedRight L qbase) (commonBase L qbase) (firstBase L qbase)+
    coarseEnd L.rhs 1 (count L) (count L) (paddedQuotient L qbase) (paddedModulus L qbase) (secondBase L qbase)

def commonLayout (L : Layout) (qbase : ℕ) : NLAFFTClientBatchedScalarColumnProductData.Layout:=
  {rows:=1,inner:=L.width,count:=L.n,keep:=count L,left:=L.usource,right:=L.vsource,
    output:=commonBase L qbase,arena:=arena L qbase}
def firstLayout (L : Layout) (qbase : ℕ) : NLAFFTClientBatchedScalarColumnProductData.Layout:=
  {rows:=L.rhs,inner:=1,count:=count L,keep:=count L,left:=paddedRight L qbase,right:=commonBase L qbase,
    output:=firstBase L qbase,arena:=arena L qbase}
def secondLayout (L : Layout) (qbase : ℕ) : NLAFFTClientBatchedScalarColumnProductData.Layout:=
  {rows:=L.rhs,inner:=1,count:=count L,keep:=count L,left:=paddedQuotient L qbase,right:=paddedModulus L qbase,
    output:=secondBase L qbase,arena:=arena L qbase}

def ProductDomain (P : NLAFFTClientBatchedScalarColumnProductData.Layout) : Prop:=
  P.keep ≤ 2*P.count+1 ∧
  P.left+2*(P.rows*(P.inner*P.count)+P.inner*P.count+P.count) ≤ P.arena ∧
  P.right+2*(P.inner*P.count+2*P.count) ≤ P.arena ∧
  P.output+2*(P.rows*P.keep+2*P.keep) ≤ P.arena ∧
  P.left+2*((P.rows*P.inner)*P.count) ≤ P.output ∧
  P.right+2*(P.inner*P.count) ≤ P.output

theorem common_domain (L : Layout) (qbase : ℕ) (hq : L.base ≤ qbase)
    (hU : L.usource+2*(L.width*L.n) ≤ L.base)
    (hV : L.vsource+2*(L.width*L.n) ≤ L.base) : ProductDomain (commonLayout L qbase) := by
  dsimp only [ProductDomain,commonLayout,arena,coarseEnd,commonBase,quotientEnd,count]
  simp only [Nat.one_mul,Nat.mul_one]
  omega

theorem first_domain (L : Layout) (qbase : ℕ) : ProductDomain (firstLayout L qbase) := by
  dsimp only [ProductDomain,firstLayout,arena,coarseEnd,resultBase,secondBase,firstBase,paddedQuotient,
    paddedModulus,paddedRight]
  simp only [Nat.one_mul,Nat.mul_one]
  omega

theorem second_domain (L : Layout) (qbase : ℕ) : ProductDomain (secondLayout L qbase) := by
  dsimp only [ProductDomain,secondLayout,arena,coarseEnd,resultBase,secondBase,firstBase,paddedQuotient,
    paddedModulus,paddedRight]
  simp only [Nat.one_mul,Nat.mul_one]
  omega

theorem right_padding_domain (L : Layout) (qbase : ℕ) (hq : L.base ≤ qbase)
    (hW : L.wsource+2*(L.rhs*L.n) ≤ L.base) :
    L.wsource+2*(L.rhs*L.n+L.n) ≤ paddedRight L qbase ∧ L.n ≤ count L := by
  dsimp only [paddedRight,commonBase,quotientEnd,count]
  omega

theorem quotient_padding_domain (L : Layout) (qbase : ℕ) :
    qbase+2*(L.rhs*quotientCount L+quotientCount L) ≤ paddedQuotient L qbase ∧ quotientCount L ≤ count L := by
  dsimp only [paddedQuotient,paddedModulus,paddedRight,commonBase,quotientEnd,quotientCount,
    NLABatchedGeneralQOrderLift.quotientCount,count]
  omega

theorem modulus_padding_domain (L : Layout) (qbase : ℕ) (hq : L.base ≤ qbase)
    (hQ : L.qsource+2*(L.n+1) ≤ L.base) :
    L.qsource+2*(modulusCount L+modulusCount L) ≤ paddedModulus L qbase ∧ modulusCount L ≤ count L := by
  have h1:=Nat.min_le_left (L.n+1) (count L)
  have h2:=Nat.min_le_right (L.n+1) (count L)
  dsimp only [paddedModulus,paddedRight,commonBase,quotientEnd,modulusCount]
  omega

theorem subtraction_domain (L : Layout) (qbase : ℕ) :
    firstBase L qbase+2*(L.rhs*count L) ≤ resultBase L qbase ∧
      secondBase L qbase+2*(L.rhs*count L) ≤ resultBase L qbase := by
  dsimp only [resultBase,secondBase]
  omega

theorem persistent_before_arena (L : Layout) (qbase : ℕ) :
    resultBase L qbase+2*(L.rhs*count L) ≤ arena L qbase := by
  dsimp only [arena]
  omega

end NLAFFTClientBatchedGeneralQRemainderData
