/-
Small character-list helpers for the `.sx` front end. The `String` API of Lean core
is in flux (slices); working on `List Char` keeps this module stable.
-/

namespace Vspa.Sx

abbrev Chars := List Char

def isSpace (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\r' || c == '\n' || c.toNat == 11 || c.toNat == 12

def isIdStart (c : Char) : Bool := c.isAlpha || c == '_'
def isIdChar (c : Char) : Bool := c.isAlphanum || c == '_'
/-- Characters allowed in an assembler label / symbol. -/
def isSymChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '.' || c == '$'

def trimL (s : Chars) : Chars := s.dropWhile isSpace
def trimC (s : Chars) : Chars := (trimL (trimL s).reverse).reverse
def trimS (s : String) : String := String.ofList (trimC s.toList)

def lowerS (s : String) : String := String.ofList (s.toList.map Char.toLower)

def startsWithC (s p : Chars) : Bool := s.take p.length == p

/-- Split at `sep`, but only at bracket depth 0 (`()`, `[]`, `{}`). -/
def splitTop (s : Chars) (sep : Char) : List Chars := Id.run do
  let mut out : Array Chars := #[]
  let mut cur : Array Char := #[]
  let mut depth : Int := 0
  for c in s do
    if c == '(' || c == '[' || c == '{' then
      depth := depth + 1; cur := cur.push c
    else if c == ')' || c == ']' || c == '}' then
      depth := depth - 1; cur := cur.push c
    else if c == sep && depth ≤ 0 then
      out := out.push cur.toList; cur := #[]
    else
      cur := cur.push c
  out := out.push cur.toList
  return out.toList

/-- Leading identifier (C rules) and the rest. -/
def takeIdent (s : Chars) : Option (String × Chars) :=
  match s with
  | c :: _ =>
    if isIdStart c then
      let id := s.takeWhile isIdChar
      some (String.ofList id, s.drop id.length)
    else none
  | [] => none

end Vspa.Sx
