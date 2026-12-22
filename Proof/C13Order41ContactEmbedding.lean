module
import all C13Order41ContactModel
import all C13SmallCliqueDenseRows

/-! Christian Hissibini, private. Realize the fixed return motif inside
the dense block, using the original two distinct clique anchors. -/
namespace Erdos556External.C13Order41ContactEmbedding

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13PathsOnDisjointSets
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior)
open C13SmallCliqueChordCap (pathSet)
open C13CliqueNineShortBudget (cliqueSet)
open C12ShortCircumference (relation)
open scoped Classical BigOperators

set_option autoImplicit false
set_option maxRecDepth 16384

abbrev model := C13Order41ContactModel.width
abbrev V := C13Order41ContactModel.V
open C13Order41ContactModel (len clique graph edge)

structure ModeOf {n : Nat} {G : Graph n} (T : Triangular G) (m : Fin 4) : Prop where
  length : len m=T.route.length
  clique : clique m=C13SmallCliqueMarkedBlocks.clique T.a

def line {m : Fin 4} (i : Fin (len m+1)) : V m := i.castAdd (clique m)
def crown {m : Fin 4} (i : Fin (clique m)) : V m := Fin.natAdd (len m+1) i

private theorem address (m : Fin 4) (i : V m) :
    (∃ j : Fin (len m+1),line j=i) ∨ (∃ j : Fin (clique m),crown j=i) := by
  by_cases side : i.val<len m+1
  · exact Or.inl ⟨⟨i.val,side⟩,Fin.ext rfl⟩
  have total : i.val<len m+1+clique m := i.isLt
  exact Or.inr ⟨⟨i.val-(len m+1),by omega⟩,Fin.ext (by change len m+1+(i.val-(len m+1))=i.val;omega)⟩

private def indexed (m : Fin 4) : Fin (clique m) :=
  ⟨1,((by decide +kernel : ∀ m : Fin 4,1<clique m) m)⟩

private def align {r : Nat} (u v : Fin r) (different : u≠v) (positive : 1<r) : Fin r ≃ Fin r :=
  let e := Equiv.swap ⟨0,by omega⟩ u
  e.trans (Equiv.swap (e ⟨1,positive⟩) v)

private theorem align_first {r : Nat} (u v : Fin r) (different : u≠v) (positive : 1<r) :
    align u v different positive ⟨0,by omega⟩=u := by
  let e := Equiv.swap (⟨0,by omega⟩ : Fin r) u
  have first : e ⟨0,by omega⟩=u := Equiv.swap_apply_left _ _
  have fresh : e ⟨1,positive⟩≠u :=
    fun hit=>by have := congrArg Fin.val (e.injective (hit.trans first.symm));simp at this
  change Equiv.swap (e ⟨1,positive⟩) v (e ⟨0,by omega⟩)=u
  rw [first,Equiv.swap_apply_of_ne_of_ne fresh.symm different]

private theorem align_last {r : Nat} (u v : Fin r) (different : u≠v) (positive : 1<r) :
    align u v different positive ⟨1,positive⟩=v := Equiv.swap_apply_left _ _

def cliqueMap {n : Nat} {G : Graph n} {T : Triangular G} {m : Fin 4} (h : ModeOf T m) :
    Fin (clique m) ≃ Fin (C13SmallCliqueMarkedBlocks.clique T.a) :=
  let l := finCongr h.clique
  let enough : 1<C13SmallCliqueMarkedBlocks.clique T.a := by
    rw [←h.clique]
    exact (by decide +kernel : ∀ m : Fin 4,1<clique m) m
  l.trans (align T.route.route.a T.route.route.b T.route.route.distinct enough)

def put {n : Nat} {G : Graph n} {T : Triangular G} {m : Fin 4} (h : ModeOf T m) (i : V m) : Fin n :=
  Fin.addCases (motive:=fun _=>Fin n) (fun j=>T.route.route.path.vertex (finCongr (congrArg (·+1) h.length) j))
    (fun j=>T.vertices (cliqueMap h j)) i

theorem imagesLine {n : Nat} {G : Graph n} {T : Triangular G} {m : Fin 4} (h : ModeOf T m)
    (i : Fin (len m+1)) :
    put h (line i)=T.route.route.path.vertex (finCongr (congrArg (·+1) h.length) i) := by
  unfold put line
  rw [Fin.addCases_left]

theorem imagesCrown {n : Nat} {G : Graph n} {T : Triangular G} {m : Fin 4} (h : ModeOf T m)
    (i : Fin (clique m)) : put h (crown i)=T.vertices (cliqueMap h i) := by
  unfold put crown
  rw [Fin.addCases_right]

def embedding {n : Nat} {G : Graph n} {T : Triangular G} {m : Fin 4} (h : ModeOf T m) : V m ↪ Fin n :=
  ⟨put h,by
    intro i j eq
    rcases address m i with ⟨a,rfl⟩|⟨a,rfl⟩ <;> rcases address m j with ⟨b,rfl⟩|⟨b,rfl⟩
    · rw [imagesLine,imagesLine] at eq
      exact congrArg line ((finCongr _).injective (T.route.route.path.injective eq))
    · rw [imagesLine,imagesCrown] at eq
      exact (T.route.route.exterior _ ⟨_,eq.symm⟩).elim
    · rw [imagesCrown,imagesLine] at eq
      exact (T.route.route.exterior _ ⟨_,eq⟩).elim
    rw [imagesCrown,imagesCrown] at eq
    exact congrArg crown ((cliqueMap h).injective (T.vertices.injective eq))⟩

theorem range_embedding {n : Nat} {G : Graph n} {T : Triangular G} {m : Fin 4} (h : ModeOf T m) :
    Set.range (embedding h)=Set.range T.route.route.path.vertex∪Set.range T.vertices := by
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    rcases address m i with ⟨j,rfl⟩|⟨j,rfl⟩
    · exact Or.inl ⟨_,(imagesLine h j).symm⟩
    exact Or.inr ⟨_,(imagesCrown h j).symm⟩
  rintro (⟨j,rfl⟩|⟨j,rfl⟩)
  · obtain ⟨i,rfl⟩ := (finCongr (congrArg (·+1) h.length)).surjective j
    exact ⟨line i,imagesLine h i⟩
  obtain ⟨i,rfl⟩ := (cliqueMap h).surjective j
  exact ⟨crown i,imagesCrown h i⟩

private theorem markedEnds (m : Fin 4) :
    ∀ i : Fin (len m+1),∀ j : Fin (clique m),
      edge m (line i) (crown j)=true →
        (i.val=0 ∧ j.val=0) ∨ (i.val=len m ∧ j.val=1) := by
  have all : ∀ m : Fin 4,∀ i : Fin (len m+1),∀ j : Fin (clique m),
      edge m (line i) (crown j)=true →
        (i.val=0 ∧ j.val=0) ∨ (i.val=len m ∧ j.val=1) := by decide +kernel
  exact all m

private theorem crossing {n : Nat} {G : Graph n} {T : Triangular G} {m : Fin 4} (h : ModeOf T m)
    (i : Fin (len m+1)) (j : Fin (clique m))
    (edgeProof : (graph m).Adj (line i) (crown j)) :
    (relation G).Adj (embedding h (line i)) (embedding h (crown j)) := by
  change (relation G).Adj (put h (line i)) (put h (crown j))
  rw [imagesLine,imagesCrown]
  rcases markedEnds m i j edgeProof with ⟨iAt,jAt⟩|⟨iAt,jAt⟩
  · have init : finCongr (congrArg (·+1) h.length) i=0 := Fin.ext iAt
    have first : T.route.route.path.vertex 0=T.route.route.x := T.route.route.path.first
    rw [init,first]
    have label : cliqueMap h j=T.route.route.a := by
      unfold cliqueMap
      rw [Equiv.trans_apply]
      change align T.route.route.a T.route.route.b _ _ _=_
      have zero : finCongr h.clique j=⟨0,by unfold C13SmallCliqueMarkedBlocks.clique;omega⟩ := Fin.ext jAt
      rw [zero,align_first]
    rw [label]
    exact T.route.route.first
  have endPos : finCongr (congrArg (·+1) h.length) i=Fin.last T.route.length :=
    Fin.ext (iAt.trans h.length)
  rw [endPos,T.route.route.path.last]
  have label : cliqueMap h j=T.route.route.b := by
    unfold cliqueMap
    rw [Equiv.trans_apply]
    change align T.route.route.a T.route.route.b _ _ _=_
    have one : finCongr h.clique j=⟨1,by unfold C13SmallCliqueMarkedBlocks.clique;omega⟩ := Fin.ext jAt
    rw [one,align_last]
  rw [label]
  exact T.route.route.last

theorem edges {n : Nat} {G : Graph n} {T : Triangular G} {m : Fin 4} (h : ModeOf T m) :
    ∀ {i j},(graph m).Adj i j → (relation G).Adj (embedding h i) (embedding h j) := by
  intro i j adj
  have l : ∀ m : Fin 4,∀ a b : Fin (len m+1),edge m (line a) (line b)=true →
      a.val+1=b.val ∨ b.val+1=a.val := by decide +kernel
  have c : ∀ m : Fin 4,∀ a b : Fin (clique m),edge m (crown a) (crown b)=true→a≠b := by decide +kernel
  rcases address m i with ⟨a,rfl⟩|⟨a,rfl⟩ <;> rcases address m j with ⟨b,rfl⟩|⟨b,rfl⟩
  · change (relation G).Adj (put h (line a)) (put h (line b))
    rw [imagesLine,imagesLine]
    have forward (a b : Fin (len m+1)) (e : a.val+1=b.val) :
        (relation G).Adj
          (T.route.route.path.vertex (finCongr (congrArg (·+1) h.length) a))
          (T.route.route.path.vertex (finCongr (congrArg (·+1) h.length) b)) := by
      have bound := b.isLt
      have actual := h.length
      let a' : Fin T.route.length := ⟨a.val,by omega⟩
      have left : finCongr (congrArg (·+1) h.length) a=a'.castSucc := rfl
      have right : finCongr (congrArg (·+1) h.length) b=a'.succ := Fin.ext e.symm
      rw [left,right]
      exact T.route.route.path.consecutive a'
    exact (l m a b adj).elim (forward a b) (fun e=>(relation G).symmetric (forward b a e))
  · exact crossing h a b adj
  · exact (relation G).symmetric (crossing h b a ((graph m).symmetric adj))
  change (relation G).Adj (put h (crown a)) (put h (crown b))
  rw [imagesCrown,imagesCrown]
  exact T.complete _ _ (fun eq=>c m a b adj ((cliqueMap h).injective eq))

#print axioms edges
end Erdos556External.C13Order41ContactEmbedding

