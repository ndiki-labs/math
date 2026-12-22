module
import all C7NineCount
namespace Erdos556External.C7NineEnd
open RamseyC9 ExteriorBlockReduction C7CoreSides C7CoreContacts C7OuterGift C7NoGift C7OuterLedger
open C7NineBasic C7NineCount
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 26000
open scoped Classical BigOperators
variable {G : Graph 25} {L R H K J : Set25}

def Shared (G : Graph 25) (R H : Set25) :=
  ∀ a∈H,∀ b∈H,G.Adj a b→∀ x∈R,∀ y∈R,G.Adj x a→G.Adj y b→x=y

theorem common (free : ¬ContainsExact G 7) (eq : H.card=7) (inc : K⊆H) (many : 4≤K.card)
    (k : Clique G K) (jsub : J⊆H) (covers : ∀ x∈H,x∈K ∨ x∈J)
    (j : 4≤J.card→Clique G J) (c : Shared G R H)
    (off : ∀ x∈H,x∈J↔∀ y∈R,¬G.Adj x y) :
    ∃ r∈R,(∀ x∈H\J,G.Adj r x)∧∀ x∈H,∀ y∈R,G.Adj x y→y=r := by
  have more := atLeastTwo free eq inc many k jsub covers j
  have touch (x : Fin 25) (hx : x∈H\J) : ∃ r∈R,G.Adj r x := by
    by_contra! none
    obtain ⟨h,e⟩ := Finset.mem_sdiff.mp hx
    exact e ((off _ h).mpr (fun y hy a=>none _ hy (G.symmetric a)))
  have inK (x : Fin 25) (hx : x∈H\J) : x∈K :=
    (covers _ (Finset.mem_sdiff.mp hx).1).resolve_right (Finset.mem_sdiff.mp hx).2
  obtain ⟨u,hu,v,hv,uv⟩ := Finset.one_lt_card.mp (show 1<(H\J).card from more)
  obtain ⟨r,hr,ru⟩ := touch _ hu
  obtain ⟨s,hs,sv⟩ := touch _ hv
  have every {x y : Fin 25} (hx : x∈H\J) (hy : y∈R) (yx : G.Adj y x) : y=r := by
    by_cases same : x=u
    · subst x
      have both := k _ (inK _ hu) _ (inK _ hv) uv
      have test := c u (inc (inK _ hu)) v (inc (inK _ hv)) both
      exact (test y hy s hs yx sv).trans (test r hr s hs ru sv).symm
    exact c x (inc (inK _ hx)) u (inc (inK _ hu)) (k _ (inK _ hx) _ (inK _ hu) same)
      y hy r hr yx ru
  refine ⟨r,hr,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,yx⟩ := touch _ hx
    exact every hx hy yx ▸ yx
  intro x hx y hy xy
  have miss : x∉J := fun h=>(off _ hx).mp h _ hy xy
  exact every (Finset.mem_sdiff.mpr ⟨hx,miss⟩) hy (G.symmetric xy)

theorem finish (free : ¬ContainsExact G 7) (ng : NoGift G) (eq : H.card=7)
    (size : R.card=9) (sa : Stable G R) (away : ∀ x∈H,x∉R)
    (inc : K⊆H) (many : 4≤K.card) (k : Clique G K)
    (jsub : J⊆H) (covers : ∀ x∈H,x∈K ∨ x∈J)
    (j : 4≤J.card→Clique G J) (c : Shared G R H)
    (off : ∀ x∈H,x∈J↔∀ y∈R,¬G.Adj x y) : False := by
  obtain ⟨r,hr,hit,line⟩ := common free eq inc many k jsub covers j c off
  have outside : r∉H := fun h=>away _ h hr
  obtain ⟨up,x,hx,room⟩ := pick free eq inc many k jsub covers j outside hit
  obtain ⟨xH,xK⟩ := Finset.mem_sdiff.mp hx
  have sz := diffsize inc rfl
  obtain ⟨y,hy,ny⟩ := fresh (U:=H\K) (D:={x}) (by rw [Finset.card_singleton];omega)
  obtain ⟨yH,yK⟩ := Finset.mem_sdiff.mp hy
  have xy : x≠y := fun e=>ny (Finset.mem_singleton.mpr e.symm)
  have xr := (off _ xH).mp ((covers _ xH).resolve_left xK)
  have yr := (off _ yH).mp ((covers _ yH).resolve_left yK)
  obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp (show 1<(K\contacts G K x).card from room)
  have avoid {a : Fin 25} (e : a∈K\contacts G K x) : ¬G.Adj x a := by
    obtain ⟨m,n⟩ := Finset.mem_sdiff.mp e
    exact fun pair=>n (member.mpr ⟨m,pair⟩)
  have slim {a : Fin 25} (e : a∈K\contacts G K x) :
      (contacts G (insert x R) a).card≤1 := by
    have sub : contacts G (insert x R) a ⊆ {r} := by
      intro w h
      obtain ⟨p,d⟩ := member.mp h
      rcases Finset.mem_insert.mp p with same|wR
      · subst w
        exact (avoid e (G.symmetric d)).elim
      exact Finset.mem_singleton.mpr (line _ (inc (Finset.mem_sdiff.mp e).1) _ wR d)
    simpa using Finset.card_le_card sub
  have ak := (Finset.mem_sdiff.mp ha).1
  have bk := (Finset.mem_sdiff.mp hb).1
  let I : Set25 := {a,b,y}
  have ay : a≠y := fun e=>yK (e ▸ ak)
  have byy : b≠y := fun e=>yK (e ▸ bk)
  have ia : a∈I := Finset.mem_insert_self _ _
  have iy : y∈I := by simp [I]
  refine makeTen ng size sa (away _ xH) xr I (three ab ay byy) ?_ ?_ ⟨a,ia,avoid ha⟩ ⟨y,iy,yr⟩
  · intro t ht
    simp only [I,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · exact ⟨away _ (inc ak),fun e=>xK (e.symm ▸ ak)⟩
    · exact ⟨away _ (inc bk),fun e=>xK (e.symm ▸ bk)⟩
    exact ⟨away _ yH,xy⟩
  intro t ht
  simp only [I,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl
  · exact slim ha
  · exact slim hb
  exact weak_on_insert _ yr

#print axioms finish
end Erdos556External.C7NineEnd
