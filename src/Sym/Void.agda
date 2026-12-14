module Sym.Void where

open import Agda.Primitive
open import Sym.Id

private variable
  ℓ : Level
  A : Set ℓ

data Void : Set where

absurd : Void -> A
absurd ()

¬_ : (S : Set ℓ) -> Set ℓ
¬_ S = S -> Void

data Top : Set where
  top : Top

