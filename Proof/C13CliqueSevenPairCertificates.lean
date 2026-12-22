module
import all C13CliqueSevenBandPaths

/-! Christian Hissibini, private. Explicit subpaths for incompatible
off-path rows at the two ends of the long return. -/
namespace Erdos556External.C13CliqueSevenPairCertificates

open RamseyC12 C13CliqueRestrictedEar C13CliqueSevenOffRows C13CliqueSevenBandPaths
set_option autoImplicit false
set_option maxRecDepth 16384

inductive Pattern where
  | leftQuad | centerQuad | rightQuad
  | left018 | left019 | left029 | left129 | left12
  | right189 | right089 | right079 | right078 | right78
  deriving DecidableEq

def bandSlots : Pattern→Finset (Fin 10)
  | .leftQuad => {0,1,2,9}
  | .centerQuad => {0,1,8,9}
  | .rightQuad => {0,7,8,9}
  | .left018 => {0,1,8}
  | .left019 => {0,1,9}
  | .left029 => {0,2,9}
  | .left129 => {1,2,9}
  | .left12 => {1,2}
  | .right189 => {1,8,9}
  | .right089 => {0,8,9}
  | .right079 => {0,7,9}
  | .right078 => {0,7,8}
  | .right78 => {7,8}

def contacts (a b : Pattern) (i : Fin 2) (j : Fin 10) : Bool :=
  decide (j∈bandSlots (if i=0 then a else b))

def noOuter (_ _ : Fin 2) : Bool := false

structure Certificate (a b : Pattern) where
  length : Nat
  lower : 5≤length
  upper : length≤7
  word : Fin (length+1)→Fin 10⊕Fin 2
  injective : Function.Injective word
  start : word 0=.inl 0
  finish : word (Fin.last length)=.inl 9
  steps : ∀ i : Fin length,edge (contacts a b) noOuter (word i.castSucc) (word i.succ)=true

private def point (i : Fin 10) : Fin 10⊕Fin 2 := .inl i
private def u : Fin 10⊕Fin 2 := .inr 0
private def v : Fin 10⊕Fin 2 := .inr 1

def leftQuadUnique : Certificate .leftQuad .leftQuad :=
  ⟨5,by decide,by decide,![point 0,point 1,u,point 2,v,point 9],
   by decide +kernel,by decide,by decide,by decide +kernel⟩
def centerQuadUnique : Certificate .centerQuad .centerQuad :=
  ⟨5,by decide,by decide,![point 0,point 1,u,point 8,v,point 9],
   by decide +kernel,by decide,by decide,by decide +kernel⟩
def rightQuadUnique : Certificate .rightQuad .rightQuad :=
  ⟨5,by decide,by decide,![point 0,u,point 7,point 8,v,point 9],
   by decide +kernel,by decide,by decide,by decide +kernel⟩
def leftCenter : Certificate .leftQuad .centerQuad :=
  ⟨5,by decide,by decide,![point 0,u,point 1,v,point 8,point 9],
   by decide +kernel,by decide,by decide,by decide +kernel⟩
def rightCenter : Certificate .rightQuad .centerQuad :=
  ⟨6,by decide,by decide,![point 0,point 1,v,point 8,point 7,u,point 9],
   by decide +kernel,by decide,by decide,by decide +kernel⟩
def left018Unique : Certificate .left018 .left018 :=
  ⟨5,by decide,by decide,![point 0,u,point 1,v,point 8,point 9],
   by decide +kernel,by decide,by decide,by decide +kernel⟩
def left018Mixed : Certificate .left018 .left019 :=
  ⟨5,by decide,by decide,![point 0,v,point 1,u,point 8,point 9],
   by decide +kernel,by decide,by decide,by decide +kernel⟩
def left129Unique : Certificate .left129 .left129 :=
  ⟨5,by decide,by decide,![point 0,point 1,u,point 2,v,point 9],
   by decide +kernel,by decide,by decide,by decide +kernel⟩
def left129Mixed : Certificate .left129 .left029 :=
  ⟨5,by decide,by decide,![point 0,point 1,u,point 2,v,point 9],
   by decide +kernel,by decide,by decide,by decide +kernel⟩
def right189Unique : Certificate .right189 .right189 :=
  ⟨5,by decide,by decide,![point 0,point 1,v,point 8,u,point 9],
   by decide +kernel,by decide,by decide,by decide +kernel⟩
def right189Mixed : Certificate .right189 .right089 :=
  ⟨5,by decide,by decide,![point 0,point 1,u,point 8,v,point 9],
   by decide +kernel,by decide,by decide,by decide +kernel⟩
def right078Unique : Certificate .right078 .right078 :=
  ⟨5,by decide,by decide,![point 0,v,point 7,u,point 8,point 9],
   by decide +kernel,by decide,by decide,by decide +kernel⟩
def right078Mixed : Certificate .right078 .right079 :=
  ⟨5,by decide,by decide,![point 0,v,point 7,u,point 8,point 9],
   by decide +kernel,by decide,by decide,by decide +kernel⟩
def leftNear029 : Certificate .left12 .left029 :=
  ⟨5,by decide,by decide,![point 0,point 1,u,point 2,v,point 9],
   by decide +kernel,by decide,by decide,by decide +kernel⟩
def leftNear129 : Certificate .left12 .left129 :=
  ⟨5,by decide,by decide,![point 0,point 1,u,point 2,v,point 9],
   by decide +kernel,by decide,by decide,by decide +kernel⟩
def rightNear079 : Certificate .right78 .right079 :=
  ⟨5,by decide,by decide,![point 0,v,point 7,u,point 8,point 9],
   by decide +kernel,by decide,by decide,by decide +kernel⟩
def rightNear078 : Certificate .right78 .right078 :=
  ⟨5,by decide,by decide,![point 0,v,point 7,u,point 8,point 9],
   by decide +kernel,by decide,by decide,by decide +kernel⟩
def leftNearQuad : Certificate .left12 .leftQuad :=
  ⟨5,by decide,by decide,![point 0,point 1,u,point 2,v,point 9],
   by decide +kernel,by decide,by decide,by decide +kernel⟩
def rightNearQuad : Certificate .right78 .rightQuad :=
  ⟨5,by decide,by decide,![point 0,v,point 7,u,point 8,point 9],
   by decide +kernel,by decide,by decide,by decide +kernel⟩
def leftQuad029 : Certificate .leftQuad .left029 :=
  ⟨5,by decide,by decide,![point 0,point 1,u,point 2,v,point 9],
   by decide +kernel,by decide,by decide,by decide +kernel⟩
def leftQuad129 : Certificate .leftQuad .left129 :=
  ⟨5,by decide,by decide,![point 0,point 1,u,point 2,v,point 9],
   by decide +kernel,by decide,by decide,by decide +kernel⟩

def rightQuad079 : Certificate .rightQuad .right079 :=
  ⟨5,by decide,by decide,![point 0,v,point 7,u,point 8,point 9],
   by decide +kernel,by decide,by decide,by decide +kernel⟩
def rightQuad078 : Certificate .rightQuad .right078 :=
  ⟨5,by decide,by decide,![point 0,v,point 7,u,point 8,point 9],
   by decide +kernel,by decide,by decide,by decide +kernel⟩

variable {n : Nat} {G : Graph n} {f : Fin 7 ↪ Fin n}

def Matches (M : Shortest G f 5) (z : Fin n) (a : Pattern) : Prop :=
  ∀ i∈bandSlots a,bandIndex M.length i∈slots M z

theorem incompatible {a b : Pattern} (proof : Certificate a b)
    (M : Shortest G f 5) (long : 11≤M.length) {x y : Fin n}
    (outX : x∉Set.range f) (outY : y∉Set.range f)
    (offX : x∉Set.range M.route.path.vertex) (offY : y∉Set.range M.route.path.vertex)
    (matchesX : Matches M x a) (matchesY : Matches M y b) : x=y := by
  by_contra ne
  let label : Fin 2 ↪ Fin n := ⟨![x,y],by
    intro i j same
    fin_cases i <;> fin_cases j <;> simp at same ⊢ <;> tauto⟩
  have out (i : Fin 2) : label i∉Set.range f := by
    fin_cases i <;> assumption
  have off (i : Fin 2) : label i∉Set.range M.route.path.vertex := by
    fin_cases i <;> assumption
  have contact (i : Fin 2) (j : Fin 10) (hit : contacts a b i j=true) :
      bandIndex M.length j∈slots M (label i) := by
    fin_cases i
    · exact matchesX j (of_decide_eq_true hit)
    exact matchesY j (of_decide_eq_true hit)
  refine excludes M long label out off (contacts a b) noOuter contact (by simp [noOuter])
    proof.lower (by have := proof.upper;omega) proof.word proof.injective proof.steps M.route.a M.route.b
    M.route.distinct ?_ ?_
  · rw [proof.start,first_band]
    exact M.route.first
  rw [proof.finish,last_band]
  exact M.route.last

#print axioms incompatible
end Erdos556External.C13CliqueSevenPairCertificates
