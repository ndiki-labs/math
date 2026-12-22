module
import all C13CliqueSevenOffRows

/-! Christian Hissibini, private. Check explicit short subpaths in the
two ends of a long return and transport their vertices into the real graph. -/
namespace Erdos556External.C13CliqueSevenBandPaths

open RamseyC12 C13CliqueRestrictedEar C13CliqueSevenLongRows C13CliqueSevenOffRows
open C12ShortCircumference (relation)
set_option autoImplicit false
set_option maxRecDepth 16384

def bandIndex (p : Nat) (i : Fin 10) : Nat :=
  if i.val < 5 then i.val else p-(9-i.val)

def internalEdge (i j : Fin 10) : Bool :=
  decide ((i.val < 5 ↔ j.val < 5) ∧ (i.val+1=j.val ∨ j.val+1=i.val))

def edge {t : Nat} (contact : Fin t→Fin 10→Bool) (outer : Fin t→Fin t→Bool) :
    Fin 10⊕Fin t → Fin 10⊕Fin t → Bool
  | .inl i,.inl j => internalEdge i j
  | .inl i,.inr j => contact j i
  | .inr i,.inl j => contact i j
  | .inr i,.inr j => outer i j

variable {n : Nat} {G : Graph n} {f : Fin 7 ↪ Fin n}

def band (M : Shortest G f 5) (long : 11≤M.length) (i : Fin 10) : Fin (M.length+1) :=
  ⟨bandIndex M.length i,by
    unfold bandIndex
    split <;> omega⟩

private theorem band_once (M : Shortest G f 5) (long : 11≤M.length) :
    Function.Injective (band M long) := by
  intro i j eq
  have same := congrArg Fin.val eq
  have iFit := i.isLt
  have jFit := j.isLt
  change bandIndex M.length i=bandIndex M.length j at same
  unfold bandIndex at same
  split_ifs at same <;> exact Fin.ext (by omega)

def vertex (M : Shortest G f 5) (long : 11≤M.length) {t : Nat} (off : Fin t ↪ Fin n) :
    Fin 10⊕Fin t → Fin n :=
  Sum.elim ((labels M) ∘ band M long) off

private theorem on_band (M : Shortest G f 5) (long : 11≤M.length) {i j : Fin 10}
    (link : internalEdge i j=true) :
    G.adj (labels M (band M long i)) (labels M (band M long j))=true := by
  have raw := of_decide_eq_true link
  have increasing (a b : Fin 10) (half : a.val < 5 ↔ b.val < 5) (advance : a.val+1=b.val) :
      G.adj (labels M (band M long a)) (labels M (band M long b))=true := by
    have hi := a.isLt
    have hj := b.isLt
    have exactStep : bandIndex M.length a+1=bandIndex M.length b := by
      unfold bandIndex
      split_ifs <;> omega
    let i : Fin M.length := ⟨bandIndex M.length a,by
      have := (band M long b).isLt
      change bandIndex M.length b<M.length+1 at this
      omega⟩
    have left : i.castSucc=band M long a := Fin.ext rfl
    have right : i.succ=band M long b := Fin.ext exactStep
    have physical := M.route.path.consecutive i
    exact left ▸ right ▸ physical
  rcases raw.2 with forward|backward
  · exact increasing i j raw.1 forward
  exact (G.symm _ _).trans (increasing j i raw.1.symm backward)

theorem excludes (M : Shortest G f 5) (long : 11≤M.length) {t k : Nat} (off : Fin t ↪ Fin n)
    (offClique : ∀ i,off i∉Set.range f) (offPath : ∀ i,off i∉Set.range M.route.path.vertex)
    (contact : Fin t→Fin 10→Bool) (outer : Fin t→Fin t→Bool)
    (realContact : ∀ i j,contact i j=true→bandIndex M.length j∈slots M (off i))
    (realOuter : ∀ i j,outer i j=true→G.adj (off i) (off j)=true)
    (len : 5≤k) (brief : k < M.length)
    (word : Fin (k+1)→Fin 10⊕Fin t) (once : Function.Injective word)
    (ok : ∀ i : Fin k,edge contact outer (word i.castSucc) (word i.succ)=true)
    (a b : Fin 7) (distinct : a≠b)
    (first : G.adj (vertex M long off (word 0)) (f a)=true)
    (last : G.adj (vertex M long off (word (Fin.last k))) (f b)=true) : False := by
  let eval := vertex M long off
  have one : Function.Injective eval := by
    intro x y eq
    rcases x with i|i <;> rcases y with j|j
    · exact congrArg Sum.inl (band_once M long ((labels M).injective eq))
    · exact (offPath j ⟨band M long i,eq⟩).elim
    · exact (offPath i ⟨band M long j,eq.symm⟩).elim
    exact congrArg Sum.inr (off.injective eq)
  have actual (i j : Fin 10⊕Fin t) (test : edge contact outer i j=true) :
      G.adj (eval i) (eval j)=true := by
    have spoke (a : Fin t) (b : Fin 10) (touch : contact a b=true) :
        G.adj (off a) (labels M (band M long b))=true := by
      obtain ⟨i,eq,actual⟩ := (witnessed M (off a) (bandIndex M.length b)).mp (realContact a b touch)
      have same : i=band M long b := Fin.ext eq
      exact same ▸ actual
    rcases i with i|i <;> rcases j with j|j
    · exact on_band M long test
    · exact (G.symm _ _).trans (spoke j i test)
    · exact spoke i j test
    exact realOuter i j test
  let path : (relation G).SimplePath k (eval (word 0)) (eval (word (Fin.last k))) :=
    ⟨eval∘word,one.comp once,rfl,rfl,fun i=>actual _ _ (ok i)⟩
  have clear (i : Fin (k+1)) : path.vertex i∉Set.range f := by
    change eval (word i)∉Set.range f
    cases t : word i with
    | inl j => exact M.route.exterior (band M long j)
    | inr j => exact offClique j
  have result := M.minimal k len ⟨eval (word 0),eval (word (Fin.last k)),a,b,distinct,first,last,path,clear⟩
  omega

theorem first_band (M : Shortest G f 5) (long : 11≤M.length) {t : Nat} (off : Fin t ↪ Fin n) :
    vertex M long off (Sum.inl 0)=M.route.x := M.route.path.first

theorem last_band (M : Shortest G f 5) (long : 11≤M.length) {t : Nat} (off : Fin t ↪ Fin n) :
    vertex M long off (Sum.inl 9)=M.route.y := by
  have aligned : band M long 9=Fin.last M.length := Fin.ext (by simp [band,bandIndex])
  change M.route.path.vertex (band M long 9)=M.route.y
  rw [aligned]
  exact M.route.path.last

#print axioms excludes
end Erdos556External.C13CliqueSevenBandPaths
