# SPDX-License-Identifier: Apache-2.0
"""A linked program as the translator sees it: its bundles in the order of their addresses."""
import decode


class Program:
    """bundles[i]: a list of (mnemonic, operands), None (no code there), or a text: why the word has no meaning here. word_of[i]: the
    number of its word; addr[w]: the byte address of word w; first[w]: the first bundle of word w (a word of two halves holds two)."""
    def __init__(self, path, decoder=None):
        d = decoder or decode.Decoder()
        self.entry, sections, self.symbols = decode.read_elf(path)
        self.bundles, self.word_of, self.addr, self.first, self.at = [], [], [], [], {}
        last = None
        for a, w in sorted(decode.code_words(path)):
            if last is not None and a != last + 8:
                self.put(last + 8, [None])
            try:
                self.put(a, d.word(w))
            except decode.Unknown as e:
                self.put(a, [f"unknown word {w:016x} ({e})"])
            last = a
        self.data = [(a, b) for _, a, f, b in sections if not f & 4]
        self.labels = {n: a for n, a in self.symbols.items() if a in self.at}
        self.tables = None

    def data_targets(self):
        """the byte addresses of the labels whose address is a word of the data (in units of 4 bytes): the table of a switch"""
        if self.tables is None:
            labels = set(self.labels.values())
            words = {int.from_bytes(b[i:i + 4], "little") for _, b in self.data for i in range(0, len(b) - 3, 4)}
            self.tables = sorted(4 * w for w in words if w and 4 * w in labels)
        return self.tables

    def put(self, address, bundles):
        self.at.setdefault(address, len(self.bundles))
        self.first.append(len(self.bundles))
        self.addr.append(address)
        for b in bundles:
            self.word_of.append(len(self.addr) - 1)
            self.bundles.append(b)

    def address(self, i):
        """of bundle i; behind the last one: of the word that would follow"""
        return self.addr[self.word_of[i]] if i < len(self.word_of) else self.addr[-1] + 8

    def where(self, i):
        b = self.bundles[i] if i < len(self.bundles) else None
        return f"{self.address(i):#x}: " + ("no code" if b is None else b if isinstance(b, str) else "; ".join(f"{m} {show(a)}".strip() for m, a in b))

    def bundle_at(self, address):
        """-> the bundle at a byte address, or None"""
        return self.at.get(address)

    def end_of_words(self, first, words):
        """the last bundle of `words` words from bundle `first` on, or None"""
        w = self.word_of[first] + words - 1
        if self.first[self.word_of[first]] != first or w >= len(self.first) or self.addr[w] != self.address(first) + 8 * (words - 1):
            return None
        return (self.first[w + 1] if w + 1 < len(self.first) else len(self.bundles)) - 1


def show(a):
    def one(x):
        if isinstance(x, tuple) and x and x[0] == "mem":
            _, base, sign, i, post = x
            s = "" if i == 0 else ("+" if sign > 0 else "-") + str(i)
            return f"[{base}]{s}" if post else f"[{base}{s}]"
        return ":".join(map(str, x)) if isinstance(x, tuple) else str(x)
    return ", ".join(map(one, a))
