"""Append-only branch links shared by the independent native trace checks."""


class BranchLinks:
    def __init__(self):
        self._links = {}

    def parent(self, owner, branch):
        link = self._links.get(branch)
        if link is None or link[0] != owner:
            raise ValueError(("not a branch of this invocation",owner,branch))
        return link[1]

    def add(self, owner, branch, parent):
        if owner <= 0 or branch <= 0 or branch in self._links:
            raise ValueError(("not a fresh branch",owner,branch))
        if parent:
            self.parent(owner,parent)
        self._links[branch] = (owner,parent)

    def path(self, owner, branch):
        # add only links to already present branches of the same owner.
        reverse = []
        while branch:
            reverse.append(branch)
            branch = self.parent(owner,branch)
        return reversed(reverse)
