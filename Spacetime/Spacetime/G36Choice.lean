module

public import Spacetime.G36Exchange
public import Spacetime.G36MovingPair

@[expose] public section

/-!
# Two launch tests, two different exchanges

The price tables in the five-site exchange obstruction and in the
fourteen-site certificate are the same. Two selected intermediate prices
suffice for both arguments. There is no sign condition. An eight-hop
exchange in a single window and two six-hop paths meeting at a common
midpoint on the ring are different events.
-/

namespace G36.MovingPair
open Site

noncomputable section

def table (p : Prices) : Exchange.Price :=
  ⟨p.a,p.b,p.c,p.d,p.e,p.f,p.g,p.h,p.i⟩

def tested (p : Prices) : Prop :=
  Exchange.price (table p) [0,1,2,1,0,1,1,1,1] = 2 * price p launch ∧
  Exchange.price (table p) [0,1,2,1,0,1,1,2,0] = 2 * price p launch

theorem split_price (p : Prices) :
    price p splitRight = p.c + p.d + p.b + 2*p.f + 2*p.h := by
  simp only [price, splitRight, near, far]
  ring

theorem tests_iff (p : Prices) : tested p ↔
    price p splitRight = price p launch ∧ price p middle = price p launch := by
  unfold tested
  rw [split_price, middle_price, launch_price]
  simp [Exchange.price, table, Exchange.near, Exchange.far]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

/-- The two selected intermediate prices are enough to certify all 324
ordered pairs. No assumption about the other ten words is needed. -/
theorem paths_from_tests (p : Prices) (h : tested p) :
    Exchange.joins.Nodup ∧ Exchange.joins.length = 324 ∧
    ∀ z ∈ Exchange.joins, Exchange.Valid (table p) Exchange.x z.1 ∧
      Exchange.Valid (table p) Exchange.y z.2 ∧ z.1.getLast? = z.2.getLast? := by
  obtain ⟨s,m⟩ := (tests_iff p).mp h
  rw [split_price, launch_price] at s
  rw [middle_price, launch_price] at m
  exact Exchange.certificate (table p) s m

/-- With arbitrary real prices, at least one of the three desiderata fails.
Either the distant alternative is cheaper, an exact eight-hop exchange is
available, or the multi-launch configuration can be made strictly cheaper. -/
theorem exchange_or_savings (p : Prices) (h : tested p)
    {m xs} (hm : 1 < m) (sep : Apart m xs) :
    price p distant < price p launch ∨ Path p 8 launch exchange ∨
    ∃ ys : List Site, ys.length = xs.length ∧ load ys = load xs ∧
      chain p hole xs - chain p hole ys =
        (price p distant - price p launch) * ((m : ℝ) - 1) ∧
      chain p hole ys < chain p hole xs := by
  obtain ⟨s,mid⟩ := (tests_iff p).mp h
  rcases lt_or_ge (price p distant) (price p launch) with less|ge
  · exact .inl less
  right
  by_cases e : Path p 8 launch exchange
  · exact .inl e
  exact .inr (savings_from_local_test p ge s mid e hm sep)

end
end G36.MovingPair

#print axioms G36.MovingPair.paths_from_tests
#print axioms G36.MovingPair.exchange_or_savings
